-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.TailBoundAlt.exists_psh_chern_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:01:25.746383+00:00
-- url     : https://prove2.me/submissions/527b9bcc-def9-48f8-aefb-29ca659aa16c

import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_f9.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLLocalStatement
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_c1.hex_8d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_SNCAtlas
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_52.hex_50.Def_ReciprocityTheory_AnalyticForms_LeviForms_PullDominateStatement
import Definitions.hex_56.hex_8e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftB
import Definitions.hex_1c.hex_8d.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailBoundA
import Theorems.hex_21.hex_68.Thm_ReciprocityTheory_AnForm_P_TailChernBound_exists_levi_nonneg_chern_bound
import Theorems.hex_0b.hex_36.Thm_P2M_ReciprocityTheory_AnForm_P_TailBoundAlt_add___ed3c98929f11
import Theorems.hex_95.hex_f2.Thm_P2M_ReciprocityTheory_AnForm_M_add___822b92b3e7e3
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open Filter Topology MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
open ReciprocityTheory.AnForm.P.TailBoundAlt
namespace ReciprocityTheory.AnForm.P.TailBoundAlt
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (Θ L : LocPot X) (hΘ : IsPotential A Θ) (hΘp : IsPosPot A Θ)
    (hL : IsPotential A L) :
    ∃ C : ℝ, 0 ≤ C ∧ IsPsh A (Θ.rsmul C + L) ∧ IsPsh A (Θ.rsmul C + L.rsmul (-1)) := by
  obtain ⟨C, hC0, hC⟩ := TailChernBound.exists_levi_nonneg_chern_bound A Θ L hΘ hΘp hL
  refine ⟨C, hC0, ?_, ?_⟩
  · intro x j y hy w
    have key : (Θ.rsmul C + L).φ x = fun z => C * Θ.φ x z + 1 * L.φ x z := by
      rw [add_φ]
      funext z
      simp [LocPot.rsmul]
    rw [key]
    exact hC 1 (fun a => by rw [one_mul]; exact neg_abs_le a) x j y hy w
  · intro x j y hy w
    have key : (Θ.rsmul C + L.rsmul (-1)).φ x = fun z => C * Θ.φ x z + (-1) * L.φ x z := by
      rw [add_φ]
      funext z
      simp [LocPot.rsmul]
    rw [key]
    exact hC (-1) (fun a => by rw [neg_one_mul, neg_le_neg_iff]; exact le_abs_self a) x j y hy w
end ReciprocityTheory.AnForm.P.TailBoundAlt
