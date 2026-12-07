-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GLUnimod.dg_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:03:37.116016+00:00
-- url     : https://prove2.me/submissions/c13670ea-1ca5-4f59-982e-ba560f4beca6

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
variable {n : ℕ}
theorem solution : dg (1 : Fin n → ℂˣ) = 1 := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
