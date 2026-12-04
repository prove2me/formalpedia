-- Prove2me | Definitions.hex_cb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraic
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T12:43:48.178484+00:00
-- url     : https://prove2.me/theorems/cb12b95c-fc84-52c2-84b0-4e5ffa05f089
-- title:
--   Even Theta Iterated Deriv Zero Algebraic
-- statement:
--   Definitions and structural lemmas for Even Theta Iterated Deriv Zero Algebraic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvenThetaIteratedDerivZeroAlgebraic.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_ad.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_TorsValsFinite
import Definitions.hex_c2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JInvNormLeOne
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaZeroAlg
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory.IsogConst
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
end GlobalTheory.ThetaZeroAlg


