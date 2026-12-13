-- Prove2me | Definitions.hex_43.hex_6d.Def_DVGrid
-- name    : DVGrid
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:32:18.8992+00:00
-- url     : https://prove2.me/theorems/436d9ebc-2229-5008-9d36-8bd82dffb32f
-- title:
--   Polynomial tests on finite rational grids
-- statement:
--   Grid points are indexed by natural numbers. Lists of monomials represent real polynomials, and pairs of these lists represent complex polynomials. Evaluation at rational points and bounds for the grid tests are computed on the codes.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.GridTest, Delayed.Proof.GridPolynomial, Delayed.Proof.GridEval, Delayed.Proof.PolyArithmetic.

import Mathlib.Data.Complex.Basic
import Definitions.hex_ec.hex_0f.Def_DVRational
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

section

/- Delayed.Proof.GridTest -/
/-!
# Certifying strict positivity on a cube

At mesh 1/n one compares each grid value to B/n, where B bounds the
variation per unit change in the largest coordinate. Compactness gives
a successful mesh for any continuous function positive on the cube.
-/

set_option autoImplicit false
namespace Delayed.Proof

variable {ι : Type}

def InCube (x : ι → ℝ) : Prop := ∀ i, |x i| ≤ 1

noncomputable def gridPoint (n : ℕ) (v : ι → Fin (2*n+1)) (i : ι) : ℝ :=
  ((v i).val : ℝ) / n - 1

theorem gridPoint_cube {n : ℕ} (hn : 0 < n) (v : ι → Fin (2*n+1)) :
    InCube (gridPoint n v) := by
  intro i
  have h : ((v i).val : ℝ) ≤ 2*n := by exact_mod_cast Nat.le_of_lt_succ (v i).isLt
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr h
  unfold gridPoint
  have hl : 0 ≤ ((v i).val:ℝ)/n := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem gridPoint_close {n : ℕ} (hn : 0 < n) (x : ι → ℝ) (hx : InCube x) :
    ∃ v : ι → Fin (2*n+1), ∀ i, |gridPoint n v i - x i| ≤ 1 / n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let m i := ⌊(x i + 1) * n⌋₊
  have upper (i) : (m i : ℝ) ≤ (x i+1)*n :=
    Nat.floor_le (mul_nonneg (by linarith only [(abs_le.mp (hx i)).1]) hn'.le)
  have bound (i) : m i ≤ 2*n := by
    have h := (upper i).trans (mul_le_mul_of_nonneg_right
      (by linarith only [(abs_le.mp (hx i)).2] : x i+1 ≤ 2) hn'.le)
    exact_mod_cast h
  refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le (bound i)⟩, fun i => ?_⟩
  change |(m i : ℝ)/n - 1 - x i| ≤ 1 / n
  have h₁ := (div_le_iff₀ hn').mpr (upper i)
  have h₂ : x i + 1 < ((m i : ℝ)+1)/n :=
    (lt_div_iff₀ hn').mpr (Nat.lt_floor_add_one _)
  rw [add_div] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith [one_div_pos.mpr hn']⟩

theorem grid_positive (f : (ι → ℝ) → ℝ) (hf : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x y, InCube x → InCube y → ∀ ε : ℝ, 0 ≤ ε → (∀ i, |x i - y i| ≤ ε) →
      f x - f y ≤ B * ε) :
    (∀ x, InCube x → 0 < f x) ↔
      ∃ n : ℕ, 0 < n ∧ ∀ v : ι → Fin (2*n+1), B / n < f (gridPoint n v) := by
  constructor
  · intro hp
    have hc : IsCompact {x : ι → ℝ | InCube x} := by
      have he : {x : ι → ℝ | InCube x} = Set.univ.pi (fun _ => Set.Icc (-1) 1) := by
        ext x
        simp [InCube, abs_le, Pi.le_def, forall_and]
      rw [he]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨fun _ => 0, fun _ => by simp⟩ hf.continuousOn
    have hx' := hp x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (B / f x)
    have hn' : 0 < n := Nat.cast_pos.mp ((div_nonneg hB hx'.le).trans_lt hn)
    refine ⟨n, hn', fun v => lt_of_lt_of_le ?_ (hmin (gridPoint_cube hn' v))⟩
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hn'), mul_comm]
    exact (div_lt_iff₀ hx').mp hn
  · rintro ⟨n, hn, cert⟩ x hx
    obtain ⟨v, hv⟩ := gridPoint_close hn x hx
    have he := h _ _ (gridPoint_cube hn v) hx (1/n) (by positivity) hv
    rw [← mul_div_assoc, mul_one] at he
    linarith only [he, cert v]

end Delayed.Proof

end

section

/- Delayed.Proof.GridPolynomial -/
/-!
# An explicit mesh criterion for two polynomials

The evaluation uses a list of monomials with repeated indices allowed.
On the unit cube a product of k coordinates changes by at most k times
the largest coordinate change. This gives an integral bound from a
bound on each coefficient.
-/

set_option autoImplicit false
namespace Delayed.Proof

variable {ι C : Type}

noncomputable def evalTerms (c : C → ℝ) (P : List (C × List ι)) (x : ι → ℝ) : ℝ :=
  (P.map fun t => c t.1 * (t.2.map x).prod).sum

def termBound (b : C → ℕ) (P : List (C × List ι)) : ℕ :=
  (P.map fun t => b t.1 * t.2.length).sum

private theorem prod_cube (x : ι → ℝ) (hx : InCube x) (l : List ι) :
    |(l.map x).prod| ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, abs_mul]
    exact (mul_le_mul (hx i) ih (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem prod_difference (x y : ι → ℝ) (hx : InCube x) (hy : InCube y)
    {ε : ℝ} (h : ∀ i, |x i - y i| ≤ ε) (l : List ι) :
    |(l.map x).prod - (l.map y).prod| ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons i l ih =>
    let X := (l.map x).prod
    let Y := (l.map y).prod
    change |x i * X - y i * Y| ≤ _
    rw [show x i * X - y i * Y = (x i - y i)*X + y i*(X-Y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm (_ * ε)]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (prod_cube x hx l)).trans (h i))
      ((mul_le_of_le_one_left (abs_nonneg _) (hy i)).trans ih)

theorem terms_difference (c : C → ℝ) (b : C → ℕ) (hb : ∀ k, |c k| ≤ b k)
    (P : List (C × List ι)) (x y : ι → ℝ) (hx : InCube x) (hy : InCube y)
    {ε : ℝ} (h : ∀ i, |x i - y i| ≤ ε) :
    evalTerms c P x - evalTerms c P y ≤ termBound b P * ε := by
  induction P with
  | nil => simp [evalTerms, termBound]
  | cons t l ih =>
    have ht := (abs_mul (c t.1) ((t.2.map x).prod - (t.2.map y).prod)).le.trans
      (mul_le_mul (hb t.1) (prod_difference x y hx hy h t.2)
        (abs_nonneg _) (Nat.cast_nonneg _))
    have hu := add_le_add ((le_abs_self _).trans ht) ih
    simp only [evalTerms, termBound, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul] at hu ⊢
    linarith only [hu]

theorem continuous_evalTerms (c : C → ℝ) (P : List (C × List ι)) :
    Continuous (evalTerms c P) := by
  have cont (l : List ι) : Continuous (fun x : ι → ℝ => (l.map x).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact (continuous_apply i).mul ih
  induction P with
  | nil => exact continuous_const
  | cons t l ih => exact (continuous_const.mul (cont t.2)).add ih

theorem polynomial_grid (c : C → ℝ) (b : C → ℕ) (hb : ∀ k, |c k| ≤ b k)
    (P Q : List (C × List ι)) :
    (∀ x, InCube x → 0 < max (evalTerms c P x) (evalTerms c Q x)) ↔
      ∃ n : ℕ, 0 < n ∧ ∀ v : ι → Fin (2*n+1),
        ((termBound b P + termBound b Q : ℕ) : ℝ) / n <
          max (evalTerms c P (gridPoint n v)) (evalTerms c Q (gridPoint n v)) := by
  refine grid_positive (fun x => max (evalTerms c P x) (evalTerms c Q x))
    ((continuous_evalTerms c P).max (continuous_evalTerms c Q)) _ (by positivity) ?_
  intro x y hx hy ε hε h
  rw [sub_le_iff_le_add, max_le_iff]
  constructor
  · exact (sub_le_iff_le_add.mp (terms_difference c b hb P x y hx hy h)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hε)
        (le_max_left _ _))
  · exact (sub_le_iff_le_add.mp (terms_difference c b hb Q x y hx hy h)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left _ _)) hε)
        (le_max_right _ _))

end Delayed.Proof

end

section

/- Delayed.Proof.GridEval -/
/-!
# Exact evaluation of polynomial codes

Both folds operate on fraction codes. An empty variable list gives a constant
term, and an empty list of terms represents the zero polynomial.
-/

open Noncomputability

namespace Delayed.Proof

abbrev PolyCode := List (Fraction × List ℕ)

def evalCode (P : PolyCode) (x : ℕ → Fraction) : Fraction :=
  (P.map fun t => t.1.times ((t.2.map x).foldr Fraction.times (1, 0, 0))).foldr
    Fraction.plus (0, 0, 0)

theorem val_times (x y : Fraction) : (x.times y).val = x.val * y.val := by
  simp only [Fraction.val, Fraction.rat_times, Rat.cast_mul]

theorem val_evalCode (P : PolyCode) (x : ℕ → Fraction) :
    (evalCode P x).val = evalTerms Fraction.val P (fun i => (x i).val) := by
  have prod (l : List ℕ) : ((l.map x).foldr Fraction.times (1, 0, 0)).val =
      (l.map fun i => (x i).val).prod := by
    induction l with
    | nil => simp [Fraction.val_eq]
    | cons i l ih => rw [List.map_cons, List.foldr_cons, val_times, ih, List.map_cons, List.prod_cons]
  induction P with
  | nil => simp [evalCode, evalTerms, Fraction.val_eq]
  | cons t P ih =>
    simp only [evalCode, evalTerms, List.map_cons, List.foldr_cons, List.sum_cons] at ih ⊢
    rw [Fraction.val_plus, val_times, prod, ih]

open Primrec in
theorem evalCode_rec {α : Type} [Primcodable α] {P : α → PolyCode} {x : α → ℕ → Fraction}
    (hP : Primrec P) (hx : Primrec₂ x) : Primrec fun a => evalCode (P a) (x a) := by
  have prod : Primrec fun p : α × Fraction × List ℕ =>
      (p.2.2.map (x p.1)).foldr Fraction.times (1, 0, 0) :=
    list_foldr (h := fun _ t => Fraction.times t.1 t.2)
      (list_map (snd.comp snd) (hx.comp (fst.comp fst) snd).to₂)
      (const (1, 0, 0)) (Fraction.times_rec.comp (fst.comp snd) (snd.comp snd)).to₂
  exact list_foldr (h := fun _ t => Fraction.plus t.1 t.2)
    (list_map hP (Fraction.times_rec.comp (fst.comp snd) prod).to₂)
    (const (0, 0, 0)) (Fraction.plus_rec.comp (fst.comp snd) (snd.comp snd)).to₂

end Delayed.Proof

end

section

/- Delayed.Proof.PolyArithmetic -/
/-!
# Primitive recursive arithmetic on polynomial codes

Products distribute over both term lists. Concatenating the variable lists
multiplies monomials, including when they share a variable.
-/

open Noncomputability

namespace Delayed.Proof

def polyConst (q : Fraction) : PolyCode := [(q, [])]

def polyVar (i : ℕ) : PolyCode := [((1, 0, 0), [i])]

def polyNeg (P : PolyCode) : PolyCode := P.map fun t => (t.1.flip, t.2)

def polyPlus (P Q : PolyCode) : PolyCode := P ++ Q

private def termTimes (t : Fraction × List ℕ) (Q : PolyCode) : PolyCode :=
  Q.map fun u => (t.1.times u.1, t.2 ++ u.2)

def polyTimes (P Q : PolyCode) : PolyCode := P.flatMap fun t => termTimes t Q

def polyPow (P : PolyCode) (n : ℕ) : PolyCode :=
  Nat.rec (motive := fun _ => PolyCode) (polyConst (1, 0, 0)) (fun _ Q => polyTimes Q P) n

section
open Primrec

theorem polyConst_rec : Primrec polyConst :=
  list_cons.comp (Primrec.id.pair (const [])) (const [])

theorem polyVar_rec : Primrec polyVar :=
  list_cons.comp ((const (1, 0, 0)).pair (list_cons.comp .id (const []))) (const [])

theorem polyNeg_rec : Primrec polyNeg :=
  list_map .id ((Fraction.flip_rec.comp (fst.comp snd)).pair (snd.comp snd)).to₂

theorem polyPlus_rec : Primrec₂ polyPlus := list_append

private theorem termTimes_rec : Primrec₂ termTimes :=
  list_map snd ((Fraction.times_rec.comp (fst.comp (fst.comp fst)) (fst.comp snd)).pair
    (list_append.comp (snd.comp (fst.comp fst)) (snd.comp snd))).to₂

theorem polyTimes_rec : Primrec₂ polyTimes :=
  list_flatMap fst (termTimes_rec.comp snd (snd.comp fst)).to₂

theorem polyPow_rec : Primrec₂ polyPow :=
  nat_rec (g := fun P t => polyTimes t.2 P) (const (polyConst (1, 0, 0)))
    (polyTimes_rec.comp (snd.comp snd) fst).to₂

end

theorem eval_polyConst (q : Fraction) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyConst q) x = q.val := by
  simp [polyConst, evalTerms]

theorem eval_polyVar (i : ℕ) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyVar i) x = x i := by
  simp [polyVar, evalTerms, Fraction.val_eq]

theorem eval_polyNeg (P : PolyCode) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyNeg P) x = -evalTerms Fraction.val P x := by
  induction P with
  | nil => simp [polyNeg, evalTerms]
  | cons t P ih =>
    simp only [polyNeg, evalTerms, List.map_cons, List.sum_cons, Fraction.val_flip] at ih ⊢
    rw [ih, neg_mul, neg_add]

theorem eval_polyPlus (P Q : PolyCode) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyPlus P Q) x =
      evalTerms Fraction.val P x + evalTerms Fraction.val Q x := by
  simp [polyPlus, evalTerms]

private theorem eval_termTimes (t : Fraction × List ℕ) (Q : PolyCode) (x : ℕ → ℝ) :
    evalTerms Fraction.val (termTimes t Q) x =
      (t.1.val * (t.2.map x).prod) * evalTerms Fraction.val Q x := by
  induction Q with
  | nil => simp [termTimes, evalTerms]
  | cons u Q ih =>
    simp only [termTimes, evalTerms, List.map_cons, List.sum_cons, val_times, List.map_append,
      List.prod_append] at ih ⊢
    rw [ih]
    ring

theorem eval_polyTimes (P Q : PolyCode) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyTimes P Q) x =
      evalTerms Fraction.val P x * evalTerms Fraction.val Q x := by
  induction P with
  | nil => simp [polyTimes, evalTerms]
  | cons t P ih =>
    change evalTerms Fraction.val (polyPlus (termTimes t Q) (polyTimes P Q)) x = _
    rw [eval_polyPlus, eval_termTimes, ih]
    simp only [evalTerms, List.map_cons, List.sum_cons, add_mul]

theorem eval_polyPow (P : PolyCode) (n : ℕ) (x : ℕ → ℝ) :
    evalTerms Fraction.val (polyPow P n) x = (evalTerms Fraction.val P x) ^ n := by
  induction n with
  | zero =>
    change evalTerms Fraction.val (polyConst (1, 0, 0)) x = _
    rw [eval_polyConst, pow_zero]
    simp [Fraction.val_eq]
  | succ n ih =>
    change evalTerms Fraction.val (polyTimes (polyPow P n) P) x = _
    rw [eval_polyTimes, ih, pow_succ]

end Delayed.Proof

end

section

/- Delayed.Proof.ComplexPoly -/
/-!
# Complex polynomials in real variables

The two components encode the real and imaginary parts. Conjugation negates
the second component, and the squared norm returns a real polynomial code.
-/

open Noncomputability

namespace Delayed.Proof

abbrev CPoly := PolyCode × PolyCode

noncomputable def evalC (z : CPoly) (x : ℕ → ℝ) : ℂ :=
  ⟨evalTerms Fraction.val z.1 x, evalTerms Fraction.val z.2 x⟩

def cpZero : CPoly := ([], [])

def cpOne : CPoly := (polyConst (1, 0, 0), [])

def cpConst (q : Fraction × Fraction) : CPoly := (polyConst q.1, polyConst q.2)

def cpPlus (z w : CPoly) : CPoly := (polyPlus z.1 w.1, polyPlus z.2 w.2)

def cpSub (z w : CPoly) : CPoly :=
  (polyPlus z.1 (polyNeg w.1), polyPlus z.2 (polyNeg w.2))

def cpTimes (z w : CPoly) : CPoly :=
  (polyPlus (polyTimes z.1 w.1) (polyNeg (polyTimes z.2 w.2)),
   polyPlus (polyTimes z.1 w.2) (polyTimes z.2 w.1))

def cpStar (z : CPoly) : CPoly := (z.1, polyNeg z.2)

def cpNormSq (z : CPoly) : PolyCode :=
  polyPlus (polyTimes z.1 z.1) (polyTimes z.2 z.2)

section
open Primrec

theorem cpConst_rec : Primrec cpConst :=
  (polyConst_rec.comp fst).pair (polyConst_rec.comp snd)

theorem cpPlus_rec : Primrec₂ cpPlus :=
  (polyPlus_rec.comp (fst.comp fst) (fst.comp snd)).pair
    (polyPlus_rec.comp (snd.comp fst) (snd.comp snd))

theorem cpSub_rec : Primrec₂ cpSub :=
  (polyPlus_rec.comp (fst.comp fst) (polyNeg_rec.comp (fst.comp snd))).pair
    (polyPlus_rec.comp (snd.comp fst) (polyNeg_rec.comp (snd.comp snd)))

theorem cpTimes_rec : Primrec₂ cpTimes :=
  (polyPlus_rec.comp (polyTimes_rec.comp (fst.comp fst) (fst.comp snd))
    (polyNeg_rec.comp (polyTimes_rec.comp (snd.comp fst) (snd.comp snd)))).pair
    (polyPlus_rec.comp (polyTimes_rec.comp (fst.comp fst) (snd.comp snd))
      (polyTimes_rec.comp (snd.comp fst) (fst.comp snd)))

theorem cpStar_rec : Primrec cpStar := fst.pair (polyNeg_rec.comp snd)

theorem cpNormSq_rec : Primrec cpNormSq :=
  polyPlus_rec.comp (polyTimes_rec.comp fst fst) (polyTimes_rec.comp snd snd)

end

theorem eval_cpZero (x : ℕ → ℝ) : evalC cpZero x = 0 := by
  apply Complex.ext <;> simp [evalC, cpZero, evalTerms]

theorem eval_cpOne (x : ℕ → ℝ) : evalC cpOne x = 1 := by
  apply Complex.ext <;> simp [evalC, cpOne, polyConst, evalTerms, Fraction.val_eq]

theorem eval_cpConst (q : Fraction × Fraction) (x : ℕ → ℝ) :
    evalC (cpConst q) x = ⟨q.1.val, q.2.val⟩ := by
  simp only [evalC, cpConst, eval_polyConst]

theorem eval_cpPlus (z w : CPoly) (x : ℕ → ℝ) :
    evalC (cpPlus z w) x = evalC z x + evalC w x := by
  apply Complex.ext <;> simp only [evalC, cpPlus, eval_polyPlus, Complex.add_re, Complex.add_im]

theorem eval_cpSub (z w : CPoly) (x : ℕ → ℝ) :
    evalC (cpSub z w) x = evalC z x - evalC w x := by
  rw [sub_eq_add_neg]
  apply Complex.ext <;> simp only [evalC, cpSub, eval_polyPlus, eval_polyNeg,
    Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im]

theorem eval_cpTimes (z w : CPoly) (x : ℕ → ℝ) :
    evalC (cpTimes z w) x = evalC z x * evalC w x := by
  apply Complex.ext <;> simp only [evalC, cpTimes, eval_polyPlus, eval_polyNeg,
    eval_polyTimes, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem eval_cpStar (z : CPoly) (x : ℕ → ℝ) :
    evalC (cpStar z) x = star (evalC z x) := by
  apply Complex.ext <;> simp only [evalC, cpStar, eval_polyNeg, Complex.star_def,
    Complex.conj_re, Complex.conj_im]

theorem eval_cpNormSq (z : CPoly) (x : ℕ → ℝ) :
    evalTerms Fraction.val (cpNormSq z) x = Complex.normSq (evalC z x) := by
  simp only [cpNormSq, eval_polyPlus, eval_polyTimes, Complex.normSq_apply, evalC]

end Delayed.Proof

end

section

/- Delayed.Proof.GridBudget -/
/-!
# Effective bounds for a coded polynomial

The numerator gives a coefficient bound because the denominator is at least one.
Summing the successors of all variable indices gives an exclusive upper bound
on every index used in evaluation, including for polynomials with no variables.
-/

open Noncomputability

namespace Delayed.Proof

def coeffBound (q : Fraction) : ℕ := q.1 + q.2.1

theorem coeffBound_spec (q : Fraction) : |q.val| ≤ coeffBound q := by
  have hd : 1 ≤ (q.2.2 : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [Fraction.val_eq, abs_div, abs_of_nonneg (zero_le_one.trans hd)]
  refine (div_le_self (abs_nonneg _) hd).trans ?_
  simpa only [coeffBound, Nat.cast_add, Nat.abs_cast] using abs_sub (q.1 : ℝ) (q.2.1 : ℝ)

def varLimit (P : List (Fraction × List ℕ)) : ℕ :=
  (P.map fun t => (t.2.map Nat.succ).sum).sum

section
open Primrec

theorem coeffBound_rec : Primrec coeffBound :=
  nat_add.comp fst (fst.comp snd)

private theorem map_sum_rec {α : Type} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun l : List α => (l.map f).sum :=
  list_foldr (h := fun _ t => t.1 + t.2) (list_map .id (hf.comp snd).to₂)
    (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂

theorem termBound_rec : Primrec (termBound (ι := ℕ) coeffBound) :=
  map_sum_rec (nat_mul.comp (coeffBound_rec.comp fst) (list_length.comp snd))

theorem varLimit_rec : Primrec varLimit :=
  map_sum_rec ((map_sum_rec succ).comp snd)

end

theorem evalTerms_congr (P : List (Fraction × List ℕ)) {x y : ℕ → ℝ}
    (h : ∀ i, i < varLimit P → x i = y i) :
    evalTerms Fraction.val P x = evalTerms Fraction.val P y := by
  unfold evalTerms
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hterm : (t.2.map Nat.succ).sum ≤ varLimit P :=
    List.le_sum_of_mem (List.mem_map_of_mem ht)
  have heq : t.2.map x = t.2.map y := by
    apply List.map_congr_left
    intro i hi
    exact h i (Nat.lt_of_succ_le ((List.le_sum_of_mem (List.mem_map_of_mem hi)).trans hterm))
  rw [heq]

end Delayed.Proof

end

section

/- Delayed.Proof.GridCertificate -/
/-!
# A primitive recursive check for a mesh certificate

One natural number supplies the digits of all grid coordinates used
by the two polynomials. The outer search needs only the mesh parameter.
-/

set_option autoImplicit false
open Noncomputability
namespace Delayed.Proof

def gridEntry (n k i : ℕ) : Fraction :=
  Fraction.over (digit (2*n+1) k i, n, 0) n

def meshCost (P Q : PolyCode) (n : ℕ) : Fraction :=
  Fraction.over (termBound coeffBound P + termBound coeffBound Q, 0, 0) n

def MeshPass (P Q : PolyCode) (n : ℕ) : Prop :=
  0 < n ∧ ∀ k < (2*n+1) ^ (varLimit P + varLimit Q),
    (meshCost P Q n).val < (evalCode P (gridEntry n k)).val ∨
    (meshCost P Q n).val < (evalCode Q (gridEntry n k)).val

private theorem gridEntry_val {n : ℕ} (hn : 0 < n) (k i : ℕ) :
    (gridEntry n k i).val = (digit (2*n+1) k i : ℝ) / n - 1 := by
  rw [gridEntry, Fraction.val, Fraction.rat_over _ _ hn]
  simp only [Fraction.rat, Nat.cast_zero, zero_add, div_one]
  push_cast
  rw [sub_div, div_self (by positivity : (n : ℝ) ≠ 0)]

private theorem meshCost_val (P Q : PolyCode) {n : ℕ} (hn : 0 < n) :
    (meshCost P Q n).val = ((termBound coeffBound P + termBound coeffBound Q : ℕ) : ℝ) / n := by
  rw [meshCost, Fraction.val, Fraction.rat_over _ _ hn]
  simp [Fraction.rat]

theorem mesh_iff (P Q : PolyCode) :
    (∀ x, InCube x → 0 < max (evalTerms Fraction.val P x) (evalTerms Fraction.val Q x)) ↔
      ∃ n, MeshPass P Q n := by
  rw [polynomial_grid _ _ coeffBound_spec]
  constructor
  · rintro ⟨n, hn, cert⟩
    refine ⟨n, hn, fun k _ => ?_⟩
    let v : ℕ → Fin (2*n+1) := fun i => ⟨digit (2*n+1) k i, Nat.mod_lt _ (by omega)⟩
    rw [← lt_max_iff, meshCost_val P Q hn, val_evalCode, val_evalCode]
    simp_rw [gridEntry_val hn]
    exact cert v
  · rintro ⟨n, hn, cert⟩
    refine ⟨n, hn, fun v => ?_⟩
    obtain ⟨k,hk,h⟩ := grid_digits (Nat.succ_pos (2*n)) (varLimit P + varLimit Q) v
    have hxy (i) (hi : i < varLimit P + varLimit Q) :
        (gridEntry n k i).val = gridPoint n v i := by
      rw [gridEntry_val hn, h i hi, gridPoint]
    have test := cert k hk
    rw [← lt_max_iff, meshCost_val P Q hn, val_evalCode, val_evalCode,
      evalTerms_congr P (x := fun i => (gridEntry n k i).val) (y := gridPoint n v)
        (fun i hi => hxy i (by omega)),
      evalTerms_congr Q (x := fun i => (gridEntry n k i).val) (y := gridPoint n v)
        (fun i hi => hxy i (by omega))] at test
    exact test

open Primrec
variable {α : Type} [Primcodable α]

theorem gridEntry_rec {n k i : α → ℕ} (hn : Primrec n) (hk : Primrec k) (hi : Primrec i) :
    Primrec fun a => gridEntry (n a) (k a) (i a) :=
  Fraction.over_rec.comp
    ((digit_rec.comp ((succ.comp (nat_mul.comp (const 2) hn)).pair (hk.pair hi))).pair
      (hn.pair (const 0))) hn

theorem meshCost_rec {P Q : α → PolyCode} {n : α → ℕ}
    (hp : Primrec P) (hq : Primrec Q) (hn : Primrec n) :
    Primrec fun a => meshCost (P a) (Q a) (n a) :=
  Fraction.over_rec.comp
    ((nat_add.comp (termBound_rec.comp hp) (termBound_rec.comp hq)).pair (const (0,0))) hn

theorem meshPass_rec {P Q : α → PolyCode} {n : α → ℕ}
    (hp : Primrec P) (hq : Primrec Q) (hn : Primrec n) :
    PrimrecPred fun a => MeshPass (P a) (Q a) (n a) := by
  have power : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have count := power.comp (succ.comp (nat_mul.comp (const 2) hn))
    (nat_add.comp (varLimit_rec.comp hp) (varLimit_rec.comp hq))
  have cost := (meshCost_rec hp hq hn).comp (fst (β := ℕ))
  have entry : Primrec₂ (fun a : α × ℕ => gridEntry (n a.1) a.2) :=
    (gridEntry_rec (hn.comp (fst.comp fst)) (snd.comp fst) snd).to₂
  exact (nat_lt.comp (const 0) hn).and (GramCode.bounded count
    ((Fraction.lt_rec.comp cost (evalCode_rec (hp.comp fst) entry)).or
      (Fraction.lt_rec.comp cost (evalCode_rec (hq.comp fst) entry))))

end Delayed.Proof

end


