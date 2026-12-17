-- Prove2me | Definitions.hex_94.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiabelianModelProperOverThetaSetupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiabelianModelProperOverThetaSetupStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:04:27.645365+00:00
-- url     : https://prove2.me/theorems/94ea33c4-1042-54d4-80d0-38760a830153
-- title:
--   Exists Semiabelian Model Proper Over Theta Setup Statement
-- statement:
--   Definitions and structural lemmas for Exists Semiabelian Model Proper Over Theta Setup Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiabelianModelProperOverThetaSetupStatement.lean

import Mathlib
import Definitions.hex_ca.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiabelianModelProperOverThetaSetup
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open Classical
attribute [local instance] Over.cartesianMonoidalCategory


