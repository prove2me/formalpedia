-- Prove2me | Definitions.hex_af.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSquaringPathWithTangentVectorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSquaringPathWithTangentVectorStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:33:41.515879+00:00
-- url     : https://prove2.me/theorems/afa55ab2-3505-5786-8992-b222bf4d0f33
-- title:
--   Exists Formal Squaring Path With Tangent Vector Statement
-- statement:
--   Definitions and structural lemmas for Exists Formal Squaring Path With Tangent Vector Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFormalSquaringPathWithTangentVectorStatement.lean

import Mathlib
import Definitions.hex_12.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFormalSquaringPathWithTangentVector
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


