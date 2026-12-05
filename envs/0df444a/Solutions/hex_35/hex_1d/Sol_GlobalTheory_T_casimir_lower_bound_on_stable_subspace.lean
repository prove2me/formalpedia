-- Prove2me | solution 1 for GlobalTheory.T.casimir_lower_bound_on_stable_subspace
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:16:19.400851+00:00
-- url     : https://prove2.me/submissions/d56f21d6-9170-4db9-9554-d4f3bc1d0b9b

import Mathlib
import Definitions.hex_af.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspaceStatement
import Theorems.hex_16.hex_37.Thm_GlobalTheory_CasimirBound_casimir_form_gt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
set_option maxHeartbeats 1000000
theorem solution : ∀ (R S : ℕ) (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (actW : Mat R S →ₗ[ℂ] Module.End ℂ W) (B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (c₀ : ℚ), IsKLieAct actW →
    (∀ w, w ∈ ⨆ μ : Ix R S → ℚ, wtSub actW μ) → IsUnitary actW B → ∀ U : Submodule ℂ W, KStable actW U →
    (∀ (ν : Ix R S → ℚ) y, y ∈ U → IsHW actW ν y → c₀ < GlobalTheory.BlockReps.casVal ν) →
    ∀ x ∈ U, x ≠ 0 → (c₀ : ℝ) * (B x x).re < (B x (GlobalTheory.BlockReps.casK actW x)).re := by
  first | exact @GlobalTheory.CasimirBound.casimir_form_gt | exact GlobalTheory.CasimirBound.casimir_form_gt | (intros; apply GlobalTheory.CasimirBound.casimir_form_gt <;> assumption)
