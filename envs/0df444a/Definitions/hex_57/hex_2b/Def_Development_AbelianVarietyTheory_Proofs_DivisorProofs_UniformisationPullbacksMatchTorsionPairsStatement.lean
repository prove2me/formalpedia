-- Prove2me | Definitions.hex_57.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbacksMatchTorsionPairsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbacksMatchTorsionPairsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T22:58:17.949169+00:00
-- url     : https://prove2.me/theorems/572b7319-74c2-5e19-8054-dfd8ae2cdecf
-- title:
--   Uniformisation Pullbacks Match Torsion Pairs Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Pullbacks Match Torsion Pairs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationPullbacksMatchTorsionPairsStatement.lean

import Mathlib
import Definitions.hex_2a.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationPullbacksMatchTorsionPairs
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


