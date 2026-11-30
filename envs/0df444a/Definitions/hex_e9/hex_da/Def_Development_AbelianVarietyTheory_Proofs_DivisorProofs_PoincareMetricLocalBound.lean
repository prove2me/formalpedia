-- Prove2me | Definitions.hex_e9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareMetricLocalBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:15:17.076013+00:00
-- url     : https://prove2.me/theorems/e9daae8a-e77c-41dc-b017-4f1cf2f5e511
-- title:
--   Poincare Metric Local Bound
-- statement:
--   Definitions and structural lemmas for Poincare Metric Local Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareMetricLocalBound.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_2d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormAtContinuousStatement
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialFormPosStatement
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormTwoSidedBoundStatement
import Definitions.hex_f8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
namespace GlobalTheory
end GlobalTheory


