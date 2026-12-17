-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a079243
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:31:20.083579+00:00
-- url     : https://prove2.me/submissions/17a26901-4b79-4136-8f14-ab48dd8f53fe

import Mathlib
import Definitions.hex_8c.hex_67.Def_Sublemma_Rem_oeis_a079243

set_option autoImplicit false

open Problem

/-!
An associative operation with `xy = yx → x = y` is a rectangular band: `xx = x`, `xyx = x`,
`xyz = xz`. Fixing `e`, `x ↦ (xe, ex)` is a bijection `S ≃ Se × eS` turning the operation into
`(a, b)(c, d) = (a, d)`, so the isomorphism class is determined by `|Se|`, a divisor of `n`, and
every divisor `d` is realised by `Fin d × Fin (n/d)`.
-/

namespace OMA.P079243

open Problem Finset

variable {n : ℕ} {op : Fin n → Fin n → Fin n}

def rows (op : Fin n → Fin n → Fin n) (e : Fin n) := #(univ.image (op · e))

section
variable (hA : ∀ x y z, op (op x y) z = op x (op y z)) (hC : IsAntiComm op)
include hA hC

lemma idem (x) : op x x = x := by_contra fun h => hC _ x h (by rw [hA])

lemma xyx (x y : Fin n) : op (op x y) x = x := by_contra fun h =>
  hC _ _ h (by rw [hA (op x y), idem hA hC, ← hA x, ← hA x x, idem hA hC])

lemma rect (x y z : Fin n) : op (op x y) z = op x z :=
  calc _ = op (op (op (op x z) x) y) (op (op z x) z) := by simp only [xyx hA hC]
    _ = op (op (op x z) (op (op x y) z)) (op x z) := by simp only [hA]
    _ = _ := xyx hA hC ..

lemma rows_indep (e e' : Fin n) : rows op e = rows op e' := by
  apply card_nbij' (op · e') (op · e) <;> intro y hy <;> obtain ⟨x, -, rfl⟩ := mem_image.mp hy <;>
    simp [← hA, rect hA hC, idem hA hC]

def decomp (e : Fin n) : Fin n ≃ (univ.image (op · e)) × univ.image (op e) where
  toFun x := (⟨_, mem_image_of_mem _ (mem_univ x)⟩, ⟨_, mem_image_of_mem _ (mem_univ x)⟩)
  invFun p := op p.1 p.2
  left_inv x := by simp only [← hA, rect hA hC, idem hA hC]
  right_inv := by
    rintro ⟨⟨_, ha⟩, _, hb⟩
    obtain ⟨u, -, rfl⟩ := mem_image.mp ha
    obtain ⟨v, -, rfl⟩ := mem_image.mp hb
    ext <;> simp only [← hA, rect hA hC, idem hA hC]

lemma decomp_mul (e a b : Fin n) :
    decomp hA hC e (op a b) = ((decomp hA hC e a).1, (decomp hA hC e b).2) := by
  ext <;> simp only [decomp, Equiv.coe_fn_mk, ← hA, rect hA hC, idem hA hC]

lemma card_eq (e : Fin n) : n = rows op e * #(univ.image (op e)) := by
  simpa only [rows, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] using Fintype.card_congr (decomp hA hC e)

end

/-- Two admissible operations with the same number of rows are isomorphic. -/
lemma iso_of_rows {op op' : Fin n → Fin n → Fin n} (hA : ∀ x y z, op (op x y) z = op x (op y z))
    (hC : IsAntiComm op) (hA' : ∀ x y z, op' (op' x y) z = op' x (op' y z)) (hC' : IsAntiComm op')
    (e : Fin n) (h : rows op e = rows op' e) : Iso op op' := by
  have hc := (card_eq hA hC e).symm.trans (card_eq hA' hC' e)
  rw [h] at hc
  refine ⟨(decomp hA hC e).trans ((Equiv.prodCongr (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact h))
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact (Nat.eq_of_mul_eq_mul_left (by
      simpa [rows] using card_pos.mpr ⟨_, mem_image_of_mem (op' · e) (mem_univ e)⟩) hc)))).trans
    (decomp hA' hC' e).symm), fun a b => (decomp hA' hC' e).injective ?_⟩
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, decomp_mul hA hC, decomp_mul hA' hC',
    Equiv.prodCongr_apply, Prod.map]

/-- The rectangular band `α × β` transported to `Fin n` along `E`. -/
def bandOf {α β : Type} (E : Fin n ≃ α × β) (x y : Fin n) := E.symm ((E x).1, (E y).2)

theorem main' (hn : 1 < n) : a n = (Nat.divisors n).card := by
  have e0 : Fin n := ⟨0, by omega⟩
  let F : Quot (fun p q : Admissible n => Iso p.1 q.1) → n.divisors :=
    Quot.lift (fun p => ⟨rows p.1 e0, Nat.mem_divisors.mpr ⟨⟨_, card_eq p.2.1 p.2.2.2.2 e0⟩,
      by omega⟩⟩) fun p q ⟨σ, hσ⟩ => Subtype.ext (show rows p.1 e0 = rows q.1 e0 by
        rw [rows_indep q.2.1 q.2.2.2.2 e0 (σ e0), rows, rows, ← card_image_of_injective _ σ.injective]
        congr 1
        ext
        simp [hσ]
        exact ⟨fun ⟨a, h⟩ => ⟨_, h⟩, fun ⟨a, h⟩ => ⟨σ.symm a, by simpa⟩⟩)
  rw [a, Nat.card_congr (Equiv.ofBijective F ⟨?_, ?_⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  · rintro ⟨p⟩ ⟨q⟩ h
    exact Quot.sound (iso_of_rows p.2.1 p.2.2.2.2 q.2.1 q.2.2.2.2 e0 (congrArg Subtype.val h))
  rintro ⟨d, hd⟩
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  let E : Fin n ≃ Fin d × Fin (n / d) :=
    (finCongr (Nat.mul_div_cancel' hdn).symm).trans finProdFinEquiv.symm
  have hA : IsAssoc (bandOf E) := by simp [IsAssoc, bandOf]
  have hC : IsAntiComm (bandOf E) := fun x y hxy h => hxy <| E.injective <| by
    simp [bandOf, Prod.ext_iff] at h; exact Prod.ext h.1 h.2.symm
  refine ⟨Quot.mk _ ⟨bandOf E, hA, fun h => hC ⟨0, by omega⟩ ⟨1, hn⟩ (by simp) (h _ _ (by simp)), fun h => h e0 e0 e0 (hA ..), hC⟩,
    Subtype.ext ?_⟩
  show #(univ.image fun x => E.symm ((E x).1, (E e0).2)) = d
  rw [show (univ.image fun x => E.symm ((E x).1, (E e0).2)) = univ.image fun i => E.symm (i, (E e0).2) by
    ext; simp; exact ⟨fun ⟨x, h⟩ => ⟨_, h⟩, fun ⟨i, h⟩ => ⟨E.symm (i, (E e0).2), by simpa⟩⟩,
    card_image_of_injective _ (fun i j h => by simpa using h), card_univ, Fintype.card_fin]

end OMA.P079243

theorem solution : ∀ n : ℕ, 1 < n → a n = (Nat.divisors n).card := fun _ hn => OMA.P079243.main' hn
