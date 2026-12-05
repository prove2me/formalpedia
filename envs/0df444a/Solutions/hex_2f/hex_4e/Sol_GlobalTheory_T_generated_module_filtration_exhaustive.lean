-- Prove2me | solution 1 for GlobalTheory.T.generated_module_filtration_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:09:54.503084+00:00
-- url     : https://prove2.me/submissions/1707531d-04c6-44c3-bb77-098ae95a8980

import Mathlib
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_02.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustiveStatement
import Theorems.hex_be.hex_53.Thm_GlobalTheory_SteepSpan_filt_exhaustive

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
theorem solution : ∀ (R S : ℕ) (M : GKMod R S) (Λ : Ix R S → ℚ) (v : M.V), IsHW M.act Λ v → genSub M.act {v} = ⊤ →
    ∀ w, ∃ k, w ∈ filt M.act (GlobalTheory.BlockReps.gen M.act v) k := by
  first | exact @GlobalTheory.SteepSpan.filt_exhaustive | exact GlobalTheory.SteepSpan.filt_exhaustive | (intros; apply GlobalTheory.SteepSpan.filt_exhaustive <;> assumption)
