-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailBoundAlt.bdry_rW_meas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:45:09.902347+00:00
-- url     : https://prove2.me/submissions/67b3b82c-39a3-45e7-b19a-b1b15b032e6f

import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Definitions.hex_43.hex_88.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundB
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_5c.hex_21.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_isClosed_bdry
import Theorems.hex_7c.hex_b2.Thm_ReciprocityTheory_AnForm_P_rW_open
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt
namespace ReciprocityTheory.AnForm.P.TailBoundAlt
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) (hL : IsPotential A L)
    (hs : IsSection A L s) : MeasurableSet (bdry s) ∧ Measurable (rW L s) := by
  classical
  obtain ⟨hrc, -⟩ := rW_open A L s hL hs
  have hbm : MeasurableSet (bdry s) := (LeviFormBoundaryTopology.isClosed_bdry hs).measurableSet
  refine ⟨hbm, ?_⟩
  have heq : rW L s = (bdry s)ᶜ.piecewise (rW L s) (fun _ => Real.exp 1) := by
    funext y
    by_cases hy : y ∈ bdry s
    · have hy' : s y y = 0 := hy
      simp [Set.piecewise, hy, rW, logNormSec, hy']
    · simp [Set.piecewise, hy]
  rw [heq]
  exact ContinuousOn.measurable_piecewise hrc continuousOn_const hbm.compl
end ReciprocityTheory.AnForm.P.TailBoundAlt
