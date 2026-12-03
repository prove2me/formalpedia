-- Prove2me | Definitions.hex_99.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GoodReductionAdaptedBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GoodReductionAdaptedBasisStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T09:10:34.667183+00:00
-- url     : https://prove2.me/theorems/99af5a0d-a82f-5287-903c-83fbe86106a7
-- title:
--   Good Reduction Adapted Basis Statement
-- statement:
--   Definitions and structural lemmas for Good Reduction Adapted Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/GoodReductionAdaptedBasisStatement.lean

import Mathlib
import Definitions.hex_40.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GoodReductionAdaptedBasis
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra


