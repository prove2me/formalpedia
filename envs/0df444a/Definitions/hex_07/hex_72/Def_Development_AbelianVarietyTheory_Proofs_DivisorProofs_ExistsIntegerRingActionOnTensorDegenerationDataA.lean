-- Prove2me | Definitions.hex_07.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRingActionOnTensorDegenerationDataA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerRingActionOnTensorDegenerationDataA
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:20:23.287569+00:00
-- url     : https://prove2.me/theorems/07723a9f-5e8a-5bc7-b3a1-5d3a0cc94911
-- title:
--   Exists Integer Ring Action On Tensor Degeneration Data A
-- statement:
--   Definitions and structural lemmas for Exists Integer Ring Action On Tensor Degeneration Data A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegerRingActionOnTensorDegenerationDataA.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_a2.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfMulComp
import Definitions.hex_27.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjTensorPowerIntMatrixEndomorphismStatement
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDegenerationTauBalancedOfAdjointIntMatriceStatement
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataSymmetricPullbackAndPsiEqTauStatement
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.TensAct
end GlobalTheory.TensAct


