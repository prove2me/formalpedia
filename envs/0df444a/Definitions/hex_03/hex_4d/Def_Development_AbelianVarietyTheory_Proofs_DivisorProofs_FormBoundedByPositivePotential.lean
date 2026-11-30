-- Prove2me | Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:12:21.136025+00:00
-- url     : https://prove2.me/theorems/034d1a03-962d-559b-bbd4-8ade4ab1f55b
-- title:
--   Form Bounded By Positive Potential
-- statement:
--   Definitions and structural lemmas for Form Bounded By Positive Potential, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotential.lean

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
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
namespace GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
end
end GlobalTheory.ChernCompare


