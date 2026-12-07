-- Prove2me | solution 2 for PositivityTheory.KB.BlockInvariants.ext_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:50.975388+00:00
-- url     : https://prove2.me/submissions/5b7433f0-5672-40aa-aeec-992d3fe58fd4

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
theorem solution {q : ℕ} (c : ℝ) (β : HS L N [⋀^Fin q]→L[ℝ] ℝ) (h : HS L N) :
    ext (c • β) h = c • ext β h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
