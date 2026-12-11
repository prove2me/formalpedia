-- Prove2me | Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSectionsOfAlgebraicAffineNbhdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSectionsOfAlgebraicAffineNbhdStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:18:20.968896+00:00
-- url     : https://prove2.me/theorems/a2eee045-cc98-5249-86a8-2f857c30e442
-- title:
--   Dense Sections Of Algebraic Affine Nbhd Statement
-- statement:
--   Definitions and structural lemmas for Dense Sections Of Algebraic Affine Nbhd Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DenseSectionsOfAlgebraicAffineNbhdStatement.lean

import Mathlib
import Definitions.hex_40.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DenseSectionsOfAlgebraicAffineNbhd
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_47.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


