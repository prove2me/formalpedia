-- Prove2me | Definitions.hex_01.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoEqOneAlongAxes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoEqOneAlongAxes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:19:46.854515+00:00
-- url     : https://prove2.me/theorems/01336329-ef1a-56ef-8ee2-b58a43e31d62
-- title:
--   Mumford Bundle Iso Eq One Along Axes
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Iso Eq One Along Axes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleIsoEqOneAlongAxes.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_99.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoCartesianSquareTrivialFirstAxisStatement
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoCartesianSquareTrivialSecondAxisStatement
import Definitions.hex_06.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoOriginOneOfGenericOriginDomainStatement
import Definitions.hex_7f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleIsoGenericOriginOneTautologicalBaseStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.TChart GlobalTheory.UT GlobalTheory.Mum.Two
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TInj
noncomputable section
namespace GlobalTheory.TInj
end GlobalTheory.TInj


