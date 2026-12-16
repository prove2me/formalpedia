-- Prove2me | Definitions.hex_58.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSubsheafLinesDegreeNonposStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSubsheafLinesDegreeNonposStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T18:31:04.346849+00:00
-- url     : https://prove2.me/theorems/5812fc38-7d99-5534-8cb1-6ff4307ddbe6
-- title:
--   Lie Subsheaf Lines Degree Nonpos Statement
-- statement:
--   Definitions and structural lemmas for Lie Subsheaf Lines Degree Nonpos Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieSubsheafLinesDegreeNonposStatement.lean

import Mathlib
import Definitions.hex_0b.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieSubsheafLinesDegreeNonpos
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


