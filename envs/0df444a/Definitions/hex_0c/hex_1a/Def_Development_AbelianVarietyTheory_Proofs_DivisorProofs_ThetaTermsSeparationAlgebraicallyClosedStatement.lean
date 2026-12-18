-- Prove2me | Definitions.hex_0c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermsSeparationAlgebraicallyClosedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermsSeparationAlgebraicallyClosedStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T00:19:43.38629+00:00
-- url     : https://prove2.me/theorems/0c1a61fe-8784-566c-8b58-ff4b345c40e9
-- title:
--   Theta Terms Separation Algebraically Closed Statement
-- statement:
--   Definitions and structural lemmas for Theta Terms Separation Algebraically Closed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermsSeparationAlgebraicallyClosedStatement.lean

import Mathlib
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermsSeparationAlgebraicallyClosed
import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep


