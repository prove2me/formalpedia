-- Prove2me | Definitions.hex_53.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationDataOfSemiAbelianSymmetryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationDataOfSemiAbelianSymmetryStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:02:54.953903+00:00
-- url     : https://prove2.me/theorems/53897bfc-9f19-5dec-be88-2b1b3b75a39e
-- title:
--   Exists Uniformisation Data Of Semi Abelian Symmetry Statement
-- statement:
--   Definitions and structural lemmas for Exists Uniformisation Data Of Semi Abelian Symmetry Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsUniformisationDataOfSemiAbelianSymmetryStatement.lean

import Mathlib
import Definitions.hex_6d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationDataOfSemiAbelianSymmetry
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory


