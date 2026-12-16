-- Prove2me | Definitions.hex_6f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauFirstCoordsOfUnitLastCoords
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauFirstCoordsOfUnitLastCoords
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:15:57.567527+00:00
-- url     : https://prove2.me/theorems/6f1c4c21-a5c1-51db-ac7e-b2386ccefea7
-- title:
--   Is Monomial Tau First Coords Of Unit Last Coords
-- statement:
--   Definitions and structural lemmas for Is Monomial Tau First Coords Of Unit Last Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsMonomialTauFirstCoordsOfUnitLastCoords.lean

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_ef.hex_94.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMonomialTauOfTauIn
import Definitions.hex_7c.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonomialTauOfPerFactor
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.Poinc.Sep
end GlobalTheory.Poinc.Sep


