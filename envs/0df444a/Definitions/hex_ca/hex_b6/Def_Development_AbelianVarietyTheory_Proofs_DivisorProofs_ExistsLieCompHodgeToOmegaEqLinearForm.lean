-- Prove2me | Definitions.hex_ca.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieCompHodgeToOmegaEqLinearForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieCompHodgeToOmegaEqLinearForm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:53:09.58549+00:00
-- url     : https://prove2.me/theorems/cab6b7fb-8e88-56b4-bad6-996d2fee7dfa
-- title:
--   Exists Lie Comp Hodge To Omega Eq Linear Form
-- statement:
--   Definitions and structural lemmas for Exists Lie Comp Hodge To Omega Eq Linear Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieCompHodgeToOmegaEqLinearForm.lean

import Mathlib
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_8e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteSpanNatCastOfIsNilpotent
import Definitions.hex_20.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiePairingCanonicalRigidifiedExtensionTangentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtExt
end GlobalTheory.PtExt


