-- Prove2me | Definitions.hex_74.hex_55.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearBlo
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_NearBlo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:53:01.999761+00:00
-- url     : https://prove2.me/theorems/74555557-ab14-57be-9e14-740087378ed2
-- title:
--   Near Blo
-- statement:
--   Definitions and structural lemmas for Near Blo, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/NearBlo.lean

import Definitions.hex_e3.hex_db.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_HkApply
import Definitions.hex_70.hex_8c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_NearFinite
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_16.hex_c2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IndependenceEigenvectors
import Definitions.hex_66.hex_34.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NonSplitSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm UpperTheory.V.Cm
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r : ℕ}
end UpperTheory.ConvolutionTheory.BW


