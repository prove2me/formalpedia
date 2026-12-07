-- Prove2me | solution 1 for ForcedGapPS.Methods.all_forced_unconverged_accepted
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T15:18:44.798131+00:00
-- url     : https://prove2.me/submissions/e9f28964-a863-4066-8ab9-f13d028df245

import Mathlib
import Definitions.hex_44.hex_eb.Def_ForcedGapPS_Methods_DecodingProblem
import Definitions.hex_61.hex_61.Def_ForcedGapPS_Methods_ForcedGap

open Matrix

open ForcedGapPS.Methods in
theorem solution {M N K : ℕ} (dec : Decoder N K)
    (D : DecodingProblem M N K) (σ : Fin M → ZMod 2) (e0 : Fin N → ZMod 2)
    (h0 : dec.baseline D σ = some e0) (hforced : ∀ i : Fin K, dec.forcedRun D σ e0 i = none) :
    (dec.classes D σ).card = 1 ∧ dec.gap D σ = ⊤ ∧
      ∀ T : ℝ, 0 ≤ T → ¬ dec.Rejects D σ T := by
  have hf : dec.found D σ = {e0} := by
    unfold Decoder.found; rw [h0]
    simp only [hforced, Option.toFinset_none]
    ext x; simp
  have hc : dec.classes D σ = {D.A *ᵥ e0} := by
    unfold Decoder.classes; rw [hf]; simp
  have hcard : (dec.classes D σ).card = 1 := by rw [hc]; simp
  have hne : dec.classes D σ ≠ ∅ := by rw [hc]; simp
  have hg : dec.gap D σ = ⊤ := by
    unfold Decoder.gap; rw [if_neg hne, if_pos hcard]
  refine ⟨hcard, hg, fun T _ => ?_⟩
  unfold Decoder.Rejects
  rw [hg]; exact not_lt.mpr le_top
