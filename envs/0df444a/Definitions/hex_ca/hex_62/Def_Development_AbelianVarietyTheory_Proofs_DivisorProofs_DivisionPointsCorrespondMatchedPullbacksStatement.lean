-- Prove2me | Definitions.hex_ca.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointsCorrespondMatchedPullbacksStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointsCorrespondMatchedPullbacksStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:04:39.792825+00:00
-- url     : https://prove2.me/theorems/ca62feeb-9e89-57ed-99d1-7b26fded11b3
-- title:
--   Division Points Correspond Matched Pullbacks Statement
-- statement:
--   Definitions and structural lemmas for Division Points Correspond Matched Pullbacks Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisionPointsCorrespondMatchedPullbacksStatement.lean

import Mathlib
import Definitions.hex_a5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisionPointsCorrespondMatchedPullbacks
import Definitions.hex_19.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtId
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


