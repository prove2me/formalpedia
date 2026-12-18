-- Prove2me | Definitions.hex_82.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackEqReducedIntersectionNumbe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalDegreePullbackEqReducedIntersectionNumbe
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:30.54415+00:00
-- url     : https://prove2.me/theorems/82d5de12-e74c-5394-b5d8-d6d847e3d925
-- title:
--   Rational Degree Pullback Eq Reduced Intersection Numbe
-- statement:
--   Definitions and structural lemmas for Rational Degree Pullback Eq Reduced Intersection Numbe, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalDegreePullbackEqReducedIntersectionNumbe.lean

import Mathlib
import Definitions.hex_69.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CharZeroFunctionField
import Definitions.hex_10.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SmallSecTensTriv_0eb743cfefdcebfb
import Definitions.hex_a6.hex_a0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__VolGe_c283be8826040447
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_05.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSemipositiveFibrewise
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveModelRationalDegree
import Definitions.hex_0c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFibreProjectiveCurve
import Definitions.hex_9a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalSubringGenericPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr
open Limits
open GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.RatFibreClosure
end GlobalTheory.RatFibreClosure


