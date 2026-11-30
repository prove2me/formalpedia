-- Prove2me | Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SeriesProportionalAddIotaIffStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SeriesProportionalAddIotaIffStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:30:07.602893+00:00
-- url     : https://prove2.me/theorems/121c021f-5800-57a4-86a8-c32f197026c5
-- title:
--   Series Proportional Add Iota Iff Statement
-- statement:
--   Definitions and structural lemmas for Series Proportional Add Iota Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SeriesProportionalAddIotaIffStatement.lean

import Mathlib
import Definitions.hex_bf.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SeriesProportionalAddIotaIff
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


