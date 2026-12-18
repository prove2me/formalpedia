-- Prove2me | Definitions.hex_72.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageUniformisedByFactorData
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageUniformisedByFactorData
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:50:43.812814+00:00
-- url     : https://prove2.me/theorems/720bb25d-044f-5666-8cd9-3f75298e4519
-- title:
--   Idempotent Image Uniformised By Factor Data
-- statement:
--   Definitions and structural lemmas for Idempotent Image Uniformised By Factor Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentImageUniformisedByFactorData.lean

import Mathlib
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_99.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationCompleteNormalBaseStatement
import Definitions.hex_3b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianGroupActionStarAdjointBundleStatement
import Definitions.hex_31.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentImageIsoUniformisedFactorOfAdjointPairStatement
import Definitions.hex_9d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationAlongGroupIsoLbIsoStatement
import Definitions.hex_cb.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRetractOfAdjointPairsStatement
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
namespace GlobalTheory.MumDesc
end GlobalTheory.MumDesc


