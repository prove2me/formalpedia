-- Prove2me | Definitions.hex_7f.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismToProjSpaceSectionPullbackCompStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismToProjSpaceSectionPullbackCompStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:27:08.858555+00:00
-- url     : https://prove2.me/theorems/7f909da6-4c7e-529b-b406-aeabdd37fd41
-- title:
--   Morphism To Proj Space Section Pullback Comp Statement
-- statement:
--   Definitions and structural lemmas for Morphism To Proj Space Section Pullback Comp Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MorphismToProjSpaceSectionPullbackCompStatement.lean

import Mathlib
import Definitions.hex_7f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MorphismToProjSpaceSectionPullbackComp
import Mathlib
import Definitions.hex_9b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ISupNonzeroLocusEmbH
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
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


