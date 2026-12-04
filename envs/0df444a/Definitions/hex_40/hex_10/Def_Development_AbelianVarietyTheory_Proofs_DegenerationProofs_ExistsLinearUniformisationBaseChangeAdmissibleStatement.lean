-- Prove2me | Definitions.hex_40.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissibleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissibleStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:35:11.711628+00:00
-- url     : https://prove2.me/theorems/4010146f-ed26-56f4-aebf-b489a38d670f
-- title:
--   Exists Linear Uniformisation Base Change Admissible Statement
-- statement:
--   Definitions and structural lemmas for Exists Linear Uniformisation Base Change Admissible Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLinearUniformisationBaseChangeAdmissibleStatement.lean

import Mathlib
import Definitions.hex_30.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLinearUniformisationBaseChangeAdmissible
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait


