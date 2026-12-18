-- Prove2me | Definitions.hex_c7.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifPullbackOfCanonicalOnStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifPullbackOfCanonicalOnStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T05:09:13.746325+00:00
-- url     : https://prove2.me/theorems/c704a942-33ec-5b37-99b8-07bee6febfeb
-- title:
--   Unif Pullback Of Canonical On Statement
-- statement:
--   Definitions and structural lemmas for Unif Pullback Of Canonical On Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnifPullbackOfCanonicalOnStatement.lean

import Mathlib
import Definitions.hex_6a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnifPullbackOfCanonicalOn
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_36.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OfFactorE
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_5e.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsThetaCompact
import Definitions.hex_28.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullData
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin GlobalTheory.TChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


