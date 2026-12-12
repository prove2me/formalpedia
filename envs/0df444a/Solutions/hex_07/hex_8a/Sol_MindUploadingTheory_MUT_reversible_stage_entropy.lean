-- Prove2me | solution 1 for MindUploadingTheory.MUT_reversible_stage_entropy
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:52:38.803913+00:00
-- url     : https://prove2.me/submissions/84f38cca-b293-4927-bfd9-a7ba43252f02

import Definitions.hex_f2.hex_61.Def_MUT_ThermalAccounting

open MindUploadingTheory

theorem solution {X M : Type}
    [Fintype X] [Fintype M] [DecidableEq M]
    (p : X → ℝ) (state : X → M) (e : M ≃ M) :
    MUT_entropyBits (MUT_pushLaw p (e ∘ state)) =
      MUT_entropyBits (MUT_pushLaw p state) := by
  unfold MUT_entropyBits
  rw [← Equiv.sum_comp e]
  simp [MUT_pushLaw]
