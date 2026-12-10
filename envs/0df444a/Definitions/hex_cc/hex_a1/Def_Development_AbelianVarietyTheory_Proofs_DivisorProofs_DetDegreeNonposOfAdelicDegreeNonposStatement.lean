-- Prove2me | Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDegreeNonposOfAdelicDegreeNonposStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDegreeNonposOfAdelicDegreeNonposStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T17:29:48.418485+00:00
-- url     : https://prove2.me/theorems/cca1b9a9-2605-5a4c-961d-5d69752c50cc
-- title:
--   Det Degree Nonpos Of Adelic Degree Nonpos Statement
-- statement:
--   Definitions and structural lemmas for Det Degree Nonpos Of Adelic Degree Nonpos Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetDegreeNonposOfAdelicDegreeNonposStatement.lean

import Mathlib
import Definitions.hex_ac.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetDegreeNonposOfAdelicDegreeNonpos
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


