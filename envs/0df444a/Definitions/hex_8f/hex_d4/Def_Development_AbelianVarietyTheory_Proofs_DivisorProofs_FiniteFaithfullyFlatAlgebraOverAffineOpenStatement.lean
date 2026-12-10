-- Prove2me | Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFaithfullyFlatAlgebraOverAffineOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFaithfullyFlatAlgebraOverAffineOpenStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:32:11.037333+00:00
-- url     : https://prove2.me/theorems/8fd47c37-37ae-5329-8382-b405f326186c
-- title:
--   Finite Faithfully Flat Algebra Over Affine Open Statement
-- statement:
--   Definitions and structural lemmas for Finite Faithfully Flat Algebra Over Affine Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFaithfullyFlatAlgebraOverAffineOpenStatement.lean

import Mathlib
import Definitions.hex_56.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFaithfullyFlatAlgebraOverAffineOpen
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
open TensorProduct


