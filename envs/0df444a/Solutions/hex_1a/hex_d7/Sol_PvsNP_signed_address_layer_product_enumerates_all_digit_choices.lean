-- Prove2me | solution 1 for PvsNP.signed_address_layer_product_enumerates_all_digit_choices
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:39:05.738754+00:00
-- url     : https://prove2.me/submissions/340fd278-ed61-4501-804a-28bd97bf9772

import Mathlib

set_option autoImplicit false

namespace PvsNP.MixedOrderLaurentSum

open LaurentPolynomial

variable {R I : Type*} [CommSemiring R] [Fintype I] [DecidableEq I]

abbrev Entry (I R : Type*) := ℤ × Matrix I I R

noncomputable def pack (p : Entry I R) : Matrix I I (LaurentPolynomial R) :=
  (T p.1 : LaurentPolynomial R) • ((C : R →+* LaurentPolynomial R).mapMatrix p.2)

def append (a b : Entry I R) : Entry I R :=
  (a.1 + b.1, a.2 * b.2)

theorem pack_append (a b : Entry I R) :
    pack (append a b) = pack a * pack b := by
  simp only [pack, append, T_add, map_mul, Matrix.smul_mul, Matrix.mul_smul, mul_smul]
  exact smul_comm (T a.1 : LaurentPolynomial R) (T b.1) _

def paths : List (Entry I R × Entry I R) → List (Entry I R)
  | [] => [(0, 1)]
  | layer :: rest => (paths rest).map (append layer.1) ++ (paths rest).map (append layer.2)

/-- Multiplying per-digit sums gives the Laurent generating matrix of
all choices, regardless of numeric significance of the processed digits.
The exponent adds the signed label of each choice. -/
theorem generating_product (layers : List (Entry I R × Entry I R)) :
    (layers.map (fun layer => pack layer.1 + pack layer.2)).prod =
      ((paths layers).map pack).sum := by
  induction layers with
  | nil => simp [paths, pack]
  | cons layer rest ih =>
    simp only [List.map_cons, List.prod_cons, paths, ih, List.map_append, List.sum_append,
      List.map_map, Function.comp_def, pack_append]
    rw [add_mul, List.sum_map_mul_left, List.sum_map_mul_left]

end PvsNP.MixedOrderLaurentSum

theorem solution {R I : Type} [CommSemiring R] [Fintype I] [DecidableEq I]
    (layers : List ((ℤ × Matrix I I R) × (ℤ × Matrix I I R))) :
    let attach := fun (a b : ℤ × Matrix I I R) => (a.1 + b.1, a.2 * b.2)
    let pack := fun (p : ℤ × Matrix I I R) =>
      (LaurentPolynomial.T p.1 : LaurentPolynomial R) •
        (LaurentPolynomial.C : R →+* LaurentPolynomial R).mapMatrix p.2
    let choices := layers.foldr (fun layer tail =>
      tail.map (attach layer.1) ++ tail.map (attach layer.2)) [(0, 1)]
    (layers.map (fun layer => pack layer.1 + pack layer.2)).prod = (choices.map pack).sum := by
  have unfoldPaths : PvsNP.MixedOrderLaurentSum.paths layers =
      layers.foldr (fun layer tail =>
        tail.map (PvsNP.MixedOrderLaurentSum.append layer.1) ++
          tail.map (PvsNP.MixedOrderLaurentSum.append layer.2)) [(0, 1)] := by
    induction layers with
    | nil => rfl
    | cons layer tail ih => simp only [PvsNP.MixedOrderLaurentSum.paths, List.foldr_cons, ih]
  change (layers.map (fun layer => PvsNP.MixedOrderLaurentSum.pack layer.1 +
      PvsNP.MixedOrderLaurentSum.pack layer.2)).prod =
    ((layers.foldr (fun layer tail => tail.map (PvsNP.MixedOrderLaurentSum.append layer.1) ++
      tail.map (PvsNP.MixedOrderLaurentSum.append layer.2)) [(0, 1)]).map
        PvsNP.MixedOrderLaurentSum.pack).sum
  rw [← unfoldPaths]
  exact PvsNP.MixedOrderLaurentSum.generating_product layers
