-- Prove2me | Definitions.hex_e4.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModerateGrowthSobolevSizeRightTranslatePolyBound
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModerateGrowthSobolevSizeRightTranslatePolyBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T09:17:38.341535+00:00
-- url     : https://prove2.me/theorems/e4245c07-9f61-57c8-8570-617b74115d00
-- title:
--   Moderate Growth Sobolev Size Right Translate Poly Bound
-- statement:
--   Definitions and structural lemmas for Moderate Growth Sobolev Size Right Translate Poly Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ModerateGrowthSobolevSizeRightTranslatePolyBound.lean

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_ab.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSizeRWordNeTopOfLe
import Definitions.hex_63.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RWordRTrAdelic
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCuspFunctionClosedUnderOperations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.Grow GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate GlobalTheory.Size
open scoped ENNReal NNReal
namespace GlobalTheory.Size.Translate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {θ : InfFam D} {V : HSp D}
end GlobalTheory.Size.Translate
end


