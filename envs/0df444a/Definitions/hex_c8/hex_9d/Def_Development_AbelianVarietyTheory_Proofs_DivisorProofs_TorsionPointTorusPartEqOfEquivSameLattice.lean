-- Prove2me | Definitions.hex_c8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTorusPartEqOfEquivSameLattice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTorusPartEqOfEquivSameLattice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:49:01.146697+00:00
-- url     : https://prove2.me/theorems/c89dae46-afae-510f-81a4-ce2b29382a04
-- title:
--   Torsion Point Torus Part Eq Of Equiv Same Lattice
-- statement:
--   Definitions and structural lemmas for Torsion Point Torus Part Eq Of Equiv Same Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointTorusPartEqOfEquivSameLattice.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsNsmulIffEq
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


