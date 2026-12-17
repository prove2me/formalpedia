-- Prove2me | Definitions.hex_b4.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivalentIdempotentImageFixedTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivalentIdempotentImageFixedTorsion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:16:24.776517+00:00
-- url     : https://prove2.me/theorems/b45f8214-cbc9-5c5c-b0c3-bceb9ef1bff0
-- title:
--   Exists Equivalent Idempotent Image Fixed Torsion
-- statement:
--   Definitions and structural lemmas for Exists Equivalent Idempotent Image Fixed Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEquivalentIdempotentImageFixedTorsion.lean

import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_fe.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GtPtAct
import Definitions.hex_d6.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndUOfOLinear
import Definitions.hex_b6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoCubeOfGeneric
import Definitions.hex_27.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FunctorialOfUnif
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorsionClause
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.EFix
end GlobalTheory.Mum.EFix


