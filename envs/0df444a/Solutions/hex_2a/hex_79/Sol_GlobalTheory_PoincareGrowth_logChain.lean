-- Prove2me | solution 1 for GlobalTheory.PoincareGrowth.logChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:48.652282+00:00
-- url     : https://prove2.me/submissions/e7809174-75a5-4209-9604-52ac7d6fd391

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound
import Theorems.hex_bc.hex_5f.Thm_GlobalTheory_T_levi_form_log_potential_formula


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
theorem _root_.solution {n : ℕ} (G : (Fin n → ℂ) → ℝ) (z w : Fin n → ℂ) (hG : ContDiffAt ℝ 2 G z)
    (hpos : 0 < G z) :
    1 / Real.pi * levi (fun y => Real.log (G y)) z w =
      1 / Real.pi * levi G z w / G z -
        1 / Real.pi * ((fderiv ℝ G z w ^ 2 + fderiv ℝ G z (Complex.I • w) ^ 2) / 4) / G z ^ 2 := by
  have h := GlobalTheory.T.levi_form_log_potential_formula (m := 1) (fun _ => (0 : ℝ)) (fun _ : Fin 1 => G) (-2) z w contDiffAt_const
    (fun _ => hG) (fun _ => hpos)
  have hf : (fun y => (0 : ℝ) + -((-2 : ℝ) / 2) * ∑ _i : Fin 1, Real.log (G y)) =
      fun y => Real.log (G y) := by
    funext y; norm_num
  have h0 : levi (fun _ : Fin n → ℂ => (0 : ℝ)) z w = 0 := by simp [levi]
  rw [hf, h0] at h
  simp only [Finset.univ_unique, Finset.sum_singleton] at h
  have hpi := Real.pi_pos
  have e1 : 1 / Real.pi * levi (fun y => Real.log (G y)) z w =
      (2 / Real.pi * levi (fun y => Real.log (G y)) z w) / 2 := by ring
  rw [e1, h]; ring
end GlobalTheory.PoincareGrowth
