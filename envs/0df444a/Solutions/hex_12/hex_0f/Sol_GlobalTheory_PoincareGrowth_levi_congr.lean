-- Prove2me | solution 1 for GlobalTheory.PoincareGrowth.levi_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:18.934508+00:00
-- url     : https://prove2.me/submissions/3bbcc85c-bb72-452c-95a7-24df63fbe9f9

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PoincareGrowth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace GlobalTheory.PoincareGrowth
theorem _root_.solution {ι : Type} [Fintype ι] {f g : (ι → ℂ) → ℝ} {z : ι → ℂ} (h : f =ᶠ[𝓝 z] g)
    (w : ι → ℂ) : levi f z w = levi g z w := by
  simp only [levi, h.fderiv.fderiv_eq]
end GlobalTheory.PoincareGrowth
