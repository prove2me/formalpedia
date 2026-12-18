-- Prove2me | Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossRelationHomGivesExpansionTermConvolutionRelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossRelationHomGivesExpansionTermConvolutionRelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:56:36.460972+00:00
-- url     : https://prove2.me/theorems/652d26f8-76be-5ad8-95e0-77a7f15e7500
-- title:
--   Cross Relation Hom Gives Expansion Term Convolution Rel Statement
-- statement:
--   Definitions and structural lemmas for Cross Relation Hom Gives Expansion Term Convolution Rel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrossRelationHomGivesExpansionTermConvolutionRelStatement.lean

import Mathlib
import Definitions.hex_a3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrossRelationHomGivesExpansionTermConvolutionRel
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two


