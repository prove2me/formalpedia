-- Prove2me | solution 1 for ForcedGapPS.Methods.modified_mld
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:21:38.146483+00:00
-- url     : https://prove2.me/submissions/2aeadb06-10f6-4fc4-ac45-0b7ba26dc3f5

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem

open Matrix

open ForcedGapPS.Methods in
theorem mm_key {M N K : ℕ} (D : DecodingProblem M N K) (i : Fin K)
    (σ : Fin M → ZMod 2) (b : ZMod 2) (e : Fin N → ZMod 2) :
    (D.modified i).H *ᵥ e = appendBit σ b ↔ D.H *ᵥ e = σ ∧ (D.A *ᵥ e) i = b := by
  have key : (D.modified i).H *ᵥ e = appendBit (D.H *ᵥ e) ((D.A *ᵥ e) i) := by
    funext r
    refine Fin.lastCases ?_ (fun r => ?_) r <;>
      simp [DecodingProblem.modified, appendBit, Matrix.mulVec, Matrix.of_apply]
  rw [key]
  constructor
  · intro h
    refine ⟨funext fun r => ?_, ?_⟩
    · have := congrFun h r.castSucc; simpa [appendBit] using this
    · have := congrFun h (Fin.last M); simpa [appendBit] using this
  · rintro ⟨h1, h2⟩; rw [h1, h2]

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (D : DecodingProblem M N K) (σ : Fin M → ZMod 2)
    (lstar : Fin K → ZMod 2) (hstar : D.IsMostLikelyClass σ lstar) (i : Fin K) :
    (D.modified i).mldValue (appendBit σ (1 - lstar i)) = D.compValue σ lstar i ∧
      ∀ e : Fin N → ZMod 2,
        (D.modified i).H *ᵥ e = appendBit σ (1 - lstar i) →
        (D.modified i).IsMostLikelyClass (appendBit σ (1 - lstar i)) (D.A *ᵥ e) →
          (D.A *ᵥ e) i ≠ lstar i ∧ D.classProb σ (D.A *ᵥ e) = D.compValue σ lstar i := by
  have z2 : ∀ x y : ZMod 2, x ≠ y ↔ x = 1 - y := by decide
  set b := 1 - lstar i with hb
  have hcp : ∀ mu, (D.modified i).classProb (appendBit σ b) mu =
      if mu i = b then D.classProb σ mu else 0 := by
    intro mu
    unfold DecodingProblem.classProb
    split_ifs with hmu
    · refine Finset.sum_congr rfl fun e _ => ?_
      have hp : (D.modified i).prob e = D.prob e := rfl
      have hA : (D.modified i).A = D.A := rfl
      rw [hp, hA]
      congr 1
      apply propext
      rw [mm_key]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3, hmu]⟩, h3⟩
    · refine Finset.sum_eq_zero fun e _ => ?_
      rw [if_neg]
      rintro ⟨h1, h3⟩
      rw [mm_key] at h1
      have hA : (D.modified i).A = D.A := rfl
      rw [hA] at h3
      exact hmu (by rw [← h3]; exact h1.2)
  have hprob : ∀ e, 0 ≤ D.prob e := by
    intro e; unfold DecodingProblem.prob
    refine Finset.prod_nonneg fun j _ => mul_nonneg (pow_nonneg ?_ _) (pow_nonneg (D.p_nonneg j) _)
    linarith [D.p_lt_half j]
  have hcnn : ∀ mu, 0 ≤ D.classProb σ mu := by
    intro mu; unfold DecodingProblem.classProb
    exact Finset.sum_nonneg fun e _ => by split_ifs <;> simp [hprob]
  have hflip : Function.update lstar i (lstar i + 1) i ≠ lstar i := by
    rw [Function.update_self]; intro h
    have : (1 : ZMod 2) = 0 := by linear_combination h
    exact absurd this (by decide)
  haveI : Nonempty {mu : Fin K → ZMod 2 // mu i ≠ lstar i} := ⟨⟨_, hflip⟩⟩
  have hb2 : BddAbove (Set.range fun mu : {mu : Fin K → ZMod 2 // mu i ≠ lstar i} =>
      D.classProb σ mu) := (Set.finite_range _).bddAbove
  have hcomp_nn : 0 ≤ D.compValue σ lstar i :=
    (hcnn _).trans (le_ciSup hb2 ⟨_, hflip⟩)
  have hle_comp : ∀ mu, mu i ≠ lstar i → D.classProb σ mu ≤ D.compValue σ lstar i :=
    fun mu h => le_ciSup hb2 ⟨mu, h⟩
  have hb1 : BddAbove (Set.range fun mu : Fin K → ZMod 2 =>
      (D.modified i).classProb (appendBit σ b) mu) := (Set.finite_range _).bddAbove
  refine ⟨?_, ?_⟩
  · unfold DecodingProblem.mldValue
    apply le_antisymm
    · refine ciSup_le fun mu => ?_
      rw [hcp]
      split_ifs with hmu
      · exact hle_comp mu ((z2 _ _).2 hmu)
      · exact hcomp_nn
    · unfold DecodingProblem.compValue
      refine ciSup_le fun mu => ?_
      have := le_ciSup hb1 mu.1
      rw [hcp, if_pos ((z2 _ _).1 mu.2)] at this
      exact this
  · intro e he hmost
    have hAi : (D.A *ᵥ e) i = b := ((mm_key D i σ b e).1 he).2
    have hne : (D.A *ᵥ e) i ≠ lstar i := (z2 _ _).2 hAi
    refine ⟨hne, le_antisymm (hle_comp _ hne) ?_⟩
    unfold DecodingProblem.compValue
    refine ciSup_le fun mu => ?_
    have := hmost mu.1
    rw [hcp, hcp, if_pos ((z2 _ _).1 mu.2), if_pos hAi] at this
    exact this
