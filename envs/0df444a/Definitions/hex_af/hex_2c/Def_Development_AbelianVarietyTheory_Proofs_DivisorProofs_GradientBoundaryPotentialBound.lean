-- Prove2me | Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradientBoundaryPotentialBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T09:52:57.865139+00:00
-- url     : https://prove2.me/theorems/af2c28be-bf73-57b3-ab61-942b02abb700
-- title:
--   Gradient Boundary Potential Bound
-- statement:
--   Definitions and structural lemmas for Gradient Boundary Potential Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradientBoundaryPotentialBound.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_21.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotentialStatement
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_30.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSectionSqSmoothStatement
import Definitions.hex_03.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormGradientLeviIdentityStatement
import Definitions.hex_f4.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNormLocalFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff


