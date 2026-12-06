-- Prove2me | Definitions.hex_83.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfProperCharZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfProperCharZeroStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:40:14.016511+00:00
-- url     : https://prove2.me/theorems/838921fc-8e97-5106-b215-82f71ac67de9
-- title:
--   Rational Squaring Paths Rigid Of Proper Char Zero Statement
-- statement:
--   Definitions and structural lemmas for Rational Squaring Paths Rigid Of Proper Char Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSquaringPathsRigidOfProperCharZeroStatement.lean

import Mathlib
import Definitions.hex_a4.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSquaringPathsRigidOfProperCharZero
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc


