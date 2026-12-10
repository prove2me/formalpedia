-- Prove2me | Definitions.hex_db.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleTrivialNearFibreFiniteStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleTrivialNearFibreFiniteStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T06:32:20.29082+00:00
-- url     : https://prove2.me/theorems/dbbd5d47-4259-5d69-925f-a1656778d670
-- title:
--   Exists Line Bundle Trivial Near Fibre Finite Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Trivial Near Fibre Finite Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleTrivialNearFibreFiniteStatement.lean

import Mathlib
import Definitions.hex_48.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleTrivialNearFibreFinite
import Definitions.hex_52.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescCocycle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LBDescent


