-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GL2LocalData_tinv_mul__fbf349d4b8c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:33:56.306029+00:00
-- url     : https://prove2.me/submissions/efd48487-a138-4acf-923c-feb1605572c7

import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_01.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationFourthHypothesis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GL2LocalData
namespace GlobalTheory.CompanionTheory.GL2LocalData
theorem _root_.solution {F : Type} [Field F] {n : Type} [Fintype n] [DecidableEq n] (h g : GL n F) :
    tinv (h * g) = tinv h * tinv g := by
  apply Units.ext
  change ((h * g)⁻¹ : GL n F).valᵀ = (h⁻¹ : GL n F).valᵀ * (g⁻¹ : GL n F).valᵀ
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]
end GlobalTheory.CompanionTheory.GL2LocalData
