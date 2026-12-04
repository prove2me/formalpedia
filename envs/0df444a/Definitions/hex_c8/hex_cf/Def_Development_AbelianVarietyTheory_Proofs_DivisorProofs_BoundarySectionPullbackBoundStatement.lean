-- Prove2me | Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:21.628317+00:00
-- url     : https://prove2.me/theorems/c8cf916a-c7ca-5c87-a316-af17cb64089b
-- title:
--   Boundary Section Pullback Bound Statement
-- statement:
--   Definitions and structural lemmas for Boundary Section Pullback Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySectionPullbackBoundStatement.lean

import Mathlib
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBound
import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal


