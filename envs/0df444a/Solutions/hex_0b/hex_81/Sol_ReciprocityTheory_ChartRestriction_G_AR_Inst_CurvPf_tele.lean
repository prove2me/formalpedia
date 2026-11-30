-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf.tele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:16:32.78348+00:00
-- url     : https://prove2.me/submissions/adfe6dc3-749a-4fba-beba-0ce4e40cbd30

import Definitions.hex_63.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_LeviLogfk
import Definitions.hex_b2.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_ArakelovInstances_TelePoint
import Theorems.hex_50.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_Ck_eq
import Theorems.hex_d8.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Inst_CurvPf_tele_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
open Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.L2DbarEstimates
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
theorem _root_.solution (b : Frame X.Ψ r) (z u : V (nd X)) (la : Wt X.Ψ r) (τ : X.Ψ) :
    ∑ i : Fin r, (la τ i : ℝ) * (Ck X b z u τ i.succ - Ck X b z u τ i.castSucc) =
      ∑ a : Fin r, ∑ j : Fin r, if (a : ℕ) < j then coef X la τ a j * ‖Yd X b z u τ j a‖ ^ 2 else 0 := by
  have hdiff : ∀ i : Fin r, Ck X b z u τ i.succ - Ck X b z u τ i.castSucc =
      ∑ a : Fin r, ∑ j : Fin r, ((if (a : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ j then (1 : ℝ) else 0) -
        (if (a : ℕ) < i ∧ (i : ℕ) ≤ j then 1 else 0)) * ((Dsg X a)⁻¹ * (Dsg X j * ‖Yd X b z u τ j a‖ ^ 2)) := by
    intro i
    rw [Ck_eq, Ck_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> ring
  calc ∑ i : Fin r, (la τ i : ℝ) * (Ck X b z u τ i.succ - Ck X b z u τ i.castSucc)
      = ∑ i : Fin r, ∑ a : Fin r, ∑ j : Fin r, (la τ i : ℝ) * (((if (a : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ j then (1 : ℝ) else 0) -
        (if (a : ℕ) < i ∧ (i : ℕ) ≤ j then 1 else 0)) * ((Dsg X a)⁻¹ * (Dsg X j * ‖Yd X b z u τ j a‖ ^ 2))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiff i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ a : Fin r, ∑ j : Fin r, ∑ i : Fin r, (la τ i : ℝ) * (((if (a : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ j then (1 : ℝ) else 0) -
        (if (a : ℕ) < i ∧ (i : ℕ) ≤ j then 1 else 0)) * ((Dsg X a)⁻¹ * (Dsg X j * ‖Yd X b z u τ j a‖ ^ 2))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      have hts := tele_sum (fun i => (la τ i : ℝ)) a j
      beta_reduce at hts
      rw [show (∑ i : Fin r, (la τ i : ℝ) * (((if (a : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ j then (1 : ℝ) else 0) -
            (if (a : ℕ) < i ∧ (i : ℕ) ≤ j then 1 else 0)) * ((Dsg X a)⁻¹ * (Dsg X j * ‖Yd X b z u τ j a‖ ^ 2)))) =
          (∑ i : Fin r, (la τ i : ℝ) * ((if (a : ℕ) < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ j then (1 : ℝ) else 0) -
            (if (a : ℕ) < i ∧ (i : ℕ) ≤ j then 1 else 0))) * ((Dsg X a)⁻¹ * (Dsg X j * ‖Yd X b z u τ j a‖ ^ 2)) from by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring, hts]
      by_cases haj : (a : ℕ) < j
      · rw [if_pos haj, if_pos haj, coef, div_eq_mul_inv]
        ring
      · rw [if_neg haj, if_neg haj, zero_mul]
end ReciprocityTheory.ChartRestriction.G.AR.Inst.CurvPf
