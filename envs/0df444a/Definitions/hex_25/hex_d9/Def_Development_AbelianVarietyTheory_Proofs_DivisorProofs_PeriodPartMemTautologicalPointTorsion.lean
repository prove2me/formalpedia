-- Prove2me | Definitions.hex_25.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodPartMemTautologicalPointTorsion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodPartMemTautologicalPointTorsion
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:56:47.65794+00:00
-- url     : https://prove2.me/theorems/25d90804-5b38-54ac-8f54-70c7f20986f5
-- title:
--   Period Part Mem Tautological Point Torsion
-- statement:
--   Definitions and structural lemmas for Period Part Mem Tautological Point Torsion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodPartMemTautologicalPointTorsion.lean

import Mathlib
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_e8.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTautologicalPointTorusExtensionStatement
import Definitions.hex_72.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalPointTorusExtensionAddStatement
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalPointZeroAndPeriodStatement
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


