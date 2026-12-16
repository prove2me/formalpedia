-- Prove2me | Definitions.hex_c5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureModuliFibreOfMonomialPeriodPreChart
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureModuliFibreOfMonomialPeriodPreChart
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:45:27.423318+00:00
-- url     : https://prove2.me/theorems/c581a76f-e989-5927-b7cc-a4fd048af1bc
-- title:
--   Mem Closure Moduli Fibre Of Monomial Period Pre Chart
-- statement:
--   Definitions and structural lemmas for Mem Closure Moduli Fibre Of Monomial Period Pre Chart, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureModuliFibreOfMonomialPeriodPreChart.lean

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_d0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFibreRegularLocalRing
import Definitions.hex_3d.hex_06.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_RegularSmooth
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FibreDense
end GlobalTheory.FibreDense


