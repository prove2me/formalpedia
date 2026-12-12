-- Prove2me | Definitions.hex_5a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneFamilyTermEqPsiThetaValueCharacterStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneFamilyTermEqPsiThetaValueCharacterStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:43:19.831614+00:00
-- url     : https://prove2.me/theorems/5aca09c6-4be6-5939-a97c-01ab58410abc
-- title:
--   Degree One Family Term Eq Psi Theta Value Character Statement
-- statement:
--   Definitions and structural lemmas for Degree One Family Term Eq Psi Theta Value Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeOneFamilyTermEqPsiThetaValueCharacterStatement.lean

import Mathlib
import Definitions.hex_60.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeOneFamilyTermEqPsiThetaValueCharacter
import Definitions.hex_aa.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTheta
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


