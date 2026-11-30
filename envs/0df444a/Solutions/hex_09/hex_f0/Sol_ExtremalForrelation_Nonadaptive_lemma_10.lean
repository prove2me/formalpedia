-- Prove2me | solution 1 for ExtremalForrelation.Nonadaptive.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:10:14.267774+00:00
-- url     : https://prove2.me/submissions/01cead64-b00a-4f70-a3bd-18677ff2071c

import Mathlib
import Definitions.hex_05.hex_70.Def_ExtremalForrelation_Nonadaptive_Pinning
import Definitions.hex_83.hex_0e.Def_ExtremalForrelation_Nonadaptive_Algorithm
import Theorems.hex_24.hex_63.Thm_ExtremalForrelation_Nonadaptive_claim_2

open Classical

namespace ExtremalForrelation.Nonadaptive.Lemma10Aux
open ExtremalForrelation.Nonadaptive

/-- Since `T ⊆ F × G`, the matchings with `T ⊆ E(π)` are exactly `Π_T`. -/
lemma filter_eq_PiT {n : ℕ} (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (H : V n ⧸ K → V n ⧸ orth K → Prop)
    (T : Finset ((V n ⧸ K) × (V n ⧸ orth K))) (hT : T ⊆ Fset Q K ×ˢ Gset Q K) :
    (PMs H).filter (fun π => T ⊆ Eset Q K π) = PiT H T := by
  unfold PiT
  apply Finset.filter_congr
  intro π _
  constructor
  · intro h e he
    have := h he
    unfold Eset at this
    obtain ⟨C, _, hC⟩ := Finset.mem_image.mp this
    rw [← hC]
  · intro h e he
    have heFG := hT he
    rw [Finset.mem_product] at heFG
    unfold Eset
    refine Finset.mem_image.mpr ⟨e.1, Finset.mem_filter.mpr ⟨heFG.1, ?_⟩, ?_⟩
    · rw [h e he]; exact heFG.2
    · rw [h e he]

/-- `|Π_T| ≤ c^{|T|} |Π|` by induction on `T`, using Claim 2. -/
lemma card_PiT_le {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r) (hgood : IsGood Q r K)
    (τ : Transcript Q) (hτ : 0 < rhoK Q K τ)
    (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3))
    (T : Finset ((V n ⧸ K) × (V n ⧸ orth K))) :
    T ⊆ Fset Q K ×ˢ Gset Q K → IsPartialMatching T →
    ((PiT (pinGraph Q K τ) T).card : ℝ) ≤
      ((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ T.card * (PMs (pinGraph Q K τ)).card := by
  have hc : (0 : ℝ) ≤ (4 : ℝ) ^ (r + 1) / 2 ^ (n / 2) := by positivity
  induction T using Finset.induction_on with
  | empty =>
    intro _ _
    simp [PiT]
  | insert e T heT ih =>
    intro hT hTm
    have hT' : T ⊆ Fset Q K ×ˢ Gset Q K := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have hTm' : IsPartialMatching T := fun a ha b hb =>
      hTm a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have heFG : e ∈ Fset Q K ×ˢ Gset Q K := hT (Finset.mem_insert_self e T)
    have hq1 : 1 ≤ Q.card := by
      rcases Nat.eq_zero_or_pos Q.card with h | h
      · exfalso
        have hQ : Q = ∅ := Finset.card_eq_zero.mp h
        have := (Finset.mem_product.mp heFG).1
        simp [Fset, hQ] at this
      · exact h
    have h2 := ExtremalForrelation.Nonadaptive.claim_2 hn Q K hK r hr hgood τ hτ hq1 hq T hT' hTm' e
      (Finset.mem_sdiff.mpr ⟨heFG, heT⟩)
    have h3 := ih hT' hTm'
    rw [Finset.card_insert_of_notMem heT, pow_succ]
    calc ((PiT (pinGraph Q K τ) (insert e T)).card : ℝ)
        ≤ (4 : ℝ) ^ (r + 1) / 2 ^ (n / 2) * (PiT (pinGraph Q K τ) T).card := h2
      _ ≤ (4 : ℝ) ^ (r + 1) / 2 ^ (n / 2) *
          (((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ T.card * (PMs (pinGraph Q K τ)).card) :=
          mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring

end ExtremalForrelation.Nonadaptive.Lemma10Aux

open ExtremalForrelation.Nonadaptive ExtremalForrelation.Nonadaptive.Lemma10Aux in
theorem solution {n : ℕ} (hn : 4 ∣ n) (Q : Finset (V n)) (K : Submodule (ZMod 2) (V n))
    (hK : Module.finrank (ZMod 2) K = n / 2) (r : ℕ) (hr : 1 ≤ r) (hgood : IsGood Q r K)
    (τ : Transcript Q) (hτ : 0 < rhoK Q K τ)
    (hq : (Q.card : ℝ) ≤ (2 : ℝ) ^ (n / 2) / 2 ^ (r + 3))
    (T : Finset ((V n ⧸ K) × (V n ⧸ orth K))) (hT : T ⊆ Fset Q K ×ˢ Gset Q K)
    (hTm : IsPartialMatching T) :
    (((PMs (pinGraph Q K τ)).filter (fun π => T ⊆ Eset Q K π)).card : ℝ) /
        (PMs (pinGraph Q K τ)).card ≤
      ((4 : ℝ) ^ (r + 1) / 2 ^ (n / 2)) ^ T.card := by
  rw [filter_eq_PiT Q K _ T hT]
  have h := card_PiT_le hn Q K hK r hr hgood τ hτ hq T hT hTm
  rcases Nat.eq_zero_or_pos (PMs (pinGraph Q K τ)).card with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]; positivity
  · rw [div_le_iff₀ (by exact_mod_cast h0)]; exact h
