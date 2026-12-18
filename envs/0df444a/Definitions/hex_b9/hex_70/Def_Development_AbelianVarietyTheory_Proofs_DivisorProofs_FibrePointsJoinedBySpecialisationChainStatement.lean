-- Prove2me | Definitions.hex_b9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePointsJoinedBySpecialisationChainStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePointsJoinedBySpecialisationChainStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:37:57.383034+00:00
-- url     : https://prove2.me/theorems/b970e6a0-7669-54da-84b8-2bb4cbff97df
-- title:
--   Fibre Points Joined By Specialisation Chain Statement
-- statement:
--   Definitions and structural lemmas for Fibre Points Joined By Specialisation Chain Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibrePointsJoinedBySpecialisationChainStatement.lean

import Mathlib
import Definitions.hex_8d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibrePointsJoinedBySpecialisationChain
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsActIffIsDiagEnd
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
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
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


