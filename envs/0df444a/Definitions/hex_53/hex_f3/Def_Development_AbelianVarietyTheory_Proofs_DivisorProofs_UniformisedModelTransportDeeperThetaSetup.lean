-- Prove2me | Definitions.hex_53.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelTransportDeeperThetaSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelTransportDeeperThetaSetup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:58:33.714608+00:00
-- url     : https://prove2.me/theorems/53f33eca-782c-5f9f-99cf-72865a078122
-- title:
--   Uniformised Model Transport Deeper Theta Setup
-- statement:
--   Definitions and structural lemmas for Uniformised Model Transport Deeper Theta Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedModelTransportDeeperThetaSetup.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_05.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrFieldValuesDeeperPointStatement
import Definitions.hex_a3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SameGenericFibreChainRescaledDeeperRealisationStatement
import Definitions.hex_6f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisationsSameGenericFibreAgreeAtPointsStatement
import Definitions.hex_7d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelBaseChangeCompleteDvrExtensionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.GLift
end GlobalTheory.Poinc.GLift


