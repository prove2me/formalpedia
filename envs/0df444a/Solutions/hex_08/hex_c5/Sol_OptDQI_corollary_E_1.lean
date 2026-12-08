-- Prove2me | solution 1 for OptDQI.corollary_E_1
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T13:58:34.972528+00:00
-- url     : https://prove2.me/submissions/1e006371-5f60-4cf7-9906-79b313d7478c

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- The sign character `z ↦ (-1)^z` of `ZMod 2`, valued in `ℤ`. -/
def sgnZ (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

lemma sgnZ_add (a b : ZMod 2) : sgnZ (a + b) = sgnZ a * sgnZ b := by
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;> decide

lemma sgnZ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgnZ (∑ i ∈ s, f i) = ∏ i ∈ s, sgnZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgnZ_add, ih]

lemma sgn_ip {k : ℕ} (x y : Fin k → ZMod 2) : sgnZ (ip x y) = ∏ i, sgnZ (x i * y i) :=
  sgnZ_sum _ _

lemma sum_sgn_ip (k : ℕ) : ∑ w : V k, sgnZ (ip w.1 w.2) = 2 ^ k := by
  rw [Fintype.sum_prod_type]
  simp only [sgn_ip]
  have h1 : ∀ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, ∏ i, sgnZ (x i * y i) =
      ∏ i, ∑ b : ZMod 2, sgnZ (x i * b) := fun x =>
    (Fintype.prod_sum (fun i b => sgnZ (x i * b))).symm
  simp only [h1]
  rw [← Fintype.prod_sum (fun i a => ∑ b : ZMod 2, sgnZ (a * b))]
  have h2 : ∑ a : ZMod 2, ∑ b : ZMod 2, sgnZ (a * b) = 2 := by decide
  simp [h2]

lemma card_R_sub_S (k : ℕ) :
    ((Finset.univ.filter (fun w : V k => ip w.1 w.2 = 0)).card : ℤ) -
      (Finset.univ.filter (fun w : V k => ip w.1 w.2 = 1)).card = 2 ^ k := by
  rw [← sum_sgn_ip k]
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases hz (ip w.1 w.2) with h | h <;> simp [h, sgnZ]

lemma card_R_add_S (k : ℕ) :
    ((Finset.univ.filter (fun w : V k => ip w.1 w.2 = 0)).card : ℤ) +
      (Finset.univ.filter (fun w : V k => ip w.1 w.2 = 1)).card = 2 ^ (2 * k) := by
  have hz : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have : (Finset.univ.filter (fun w : V k => ip w.1 w.2 = 0)).card +
      (Finset.univ.filter (fun w : V k => ip w.1 w.2 = 1)).card = Fintype.card (V k) := by
    rw [← Finset.card_univ,
      ← Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun w : V k => ip w.1 w.2 = 0)]
    congr 2
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hz (ip w.1 w.2) with h | h <;> simp [h]
  have hc : Fintype.card (V k) = 2 ^ (2 * k) := by
    simp [Fintype.card_prod, ZMod.card, ← pow_add, two_mul]
  exact_mod_cast this.trans hc

lemma ncard_eq_filter (k : ℕ) (c : ZMod 2) :
    ((((⊤ : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ {w | ip w.1 w.2 = c}).ncard) =
      (Finset.univ.filter (fun w : V k => ip w.1 w.2 = c)).card := by
  rw [AffineSubspace.top_coe, Set.univ_inter, ← Set.ncard_coe_finset]
  congr 1; ext w; simp

theorem e1_main (k : ℕ) (hk : 1 ≤ k) :
    ((((⊤ : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ Rset k).ncard : ℤ) =
      2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
    ((((⊤ : AffineSubspace (ZMod 2) (V k)) : Set (V k)) ∩ Sset k).ncard : ℤ) =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) := by
  have hR := ncard_eq_filter k 0
  have hS := ncard_eq_filter k 1
  simp only [Rset, Sset]
  rw [hR, hS]
  have h1 := card_R_sub_S k
  have h2 := card_R_add_S k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  rw [e1, Nat.add_sub_cancel]
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring] at h2
  rw [pow_succ] at h1 h2
  constructor <;> linarith

end OptDQI

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ((((⊤ : AffineSubspace (ZMod 2) (OptDQI.V k)) : Set (OptDQI.V k)) ∩ OptDQI.Rset k).ncard : ℤ) =
      2 ^ (2 * k - 1) + 2 ^ (k - 1) ∧
    ((((⊤ : AffineSubspace (ZMod 2) (OptDQI.V k)) : Set (OptDQI.V k)) ∩ OptDQI.Sset k).ncard : ℤ) =
      2 ^ (2 * k - 1) - 2 ^ (k - 1) :=
  OptDQI.e1_main k hk
