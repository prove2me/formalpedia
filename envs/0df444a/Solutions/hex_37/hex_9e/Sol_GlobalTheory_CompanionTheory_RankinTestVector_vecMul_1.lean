-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.vecMul_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T10:01:58.695329+00:00
-- url     : https://prove2.me/submissions/34c23af2-e911-4ebf-b85a-b55e32a99046

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (r : Fin 2 → F) (x : GL (Fin 2) F) :
    (r ᵥ* (x : Matrix (Fin 2) (Fin 2) F)) 1 = r 0 * x 0 1 + r 1 * x 1 1 := by
  simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
