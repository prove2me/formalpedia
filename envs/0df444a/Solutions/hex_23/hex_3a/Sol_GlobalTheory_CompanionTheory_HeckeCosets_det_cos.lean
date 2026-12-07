-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.det_cos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:59:23.81898+00:00
-- url     : https://prove2.me/submissions/9421ac0f-6195-4a61-8a9a-32d8ef96c199

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (ϖ : Fˣ) (i : Option F) :
    ((cos ϖ i : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = ϖ := by 
  cases i <;> simp [cos, upm, uni2, dg2, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
