-- Prove2me | Definitions.hex_cf.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSiegelFibreEqLevelSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointSiegelFibreEqLevelSection
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:29.022203+00:00
-- url     : https://prove2.me/theorems/cfb441a4-5c91-5ea3-af79-c64b5e9f2b3e
-- title:
--   Torsion Point Siegel Fibre Eq Level Section
-- statement:
--   Definitions and structural lemmas for Torsion Point Siegel Fibre Eq Level Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointSiegelFibreEqLevelSection.lean

import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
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
namespace GlobalTheory.TInj
end GlobalTheory.TInj


