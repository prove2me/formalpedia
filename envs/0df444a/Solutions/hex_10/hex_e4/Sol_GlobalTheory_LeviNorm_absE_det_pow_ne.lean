-- Prove2me | solution 1 for GlobalTheory.LeviNorm.absE_det_pow_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:11.248481+00:00
-- url     : https://prove2.me/submissions/b29f7a18-31f2-4f02-b660-24946ce72e02

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_f6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PhaseApply
import Definitions.hex_9d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModuleStatement
import Definitions.hex_7f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralLeviPhaseChangeOfVariables
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LeviNorm
variable {D : D7}
namespace GlobalTheory.LeviNorm
theorem _root_.solution {r : ℕ} (a : GL (Fin r) (AE D)) (k : ℕ) :
    ((GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ENNReal) ^ k) ≠ 0 ∧
      ((GlobalTheory.Doubling.absE D.host.F D.host.E (Matrix.GeneralLinearGroup.det a) : ENNReal) ^ k) ≠ ⊤ :=
  ⟨pow_ne_zero _ (ENNReal.coe_ne_zero.2 ((Group.isUnit (Matrix.GeneralLinearGroup.det a)).map
    (GlobalTheory.Doubling.absE D.host.F D.host.E)).ne_zero), ENNReal.pow_ne_top ENNReal.coe_ne_top⟩
end GlobalTheory.LeviNorm
