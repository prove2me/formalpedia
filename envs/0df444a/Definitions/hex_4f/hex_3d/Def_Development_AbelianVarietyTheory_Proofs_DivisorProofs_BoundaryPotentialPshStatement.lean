-- Prove2me | Definitions.hex_4f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPshStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:43:46.56916+00:00
-- url     : https://prove2.me/theorems/4f3dcfb3-900f-4328-85c9-87d884bddd31
-- title:
--   Boundary Potential Psh Statement
-- statement:
--   Definitions and structural lemmas for Boundary Potential Psh Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialPshStatement.lean

import Mathlib
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPsh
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


