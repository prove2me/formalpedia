-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.mixed_integral_inclusion_exclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:53.012778+00:00
-- url     : https://prove2.me/submissions/5d37e5b3-79d8-4ecf-8a40-889cf999482c

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Theorems.hex_b6.hex_70.Thm_ReciprocityTheory_AnForm_P_locDens_expand
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (P : Fin e → LocPot X), IsPotential A Θ → (∀ i, IsPotential A (P i)) →
    ∀ g : X → ℝ, Continuous g →
      mInt A (fun i => P i + Θ.rsmul (-1)) g =
        ∑ S : Finset (Fin e), (-1 : ℝ) ^ (e - S.card) *
          mInt A (fun i => if i ∈ S then P i else Θ) g := by
  intro e X _ _ _ A Θ P hΘ hP g hg
  classical
  have hpot : ∀ S : Finset (Fin e), ∀ i, IsPotential A (if i ∈ S then P i else Θ) := by
    intro S i; split_ifs; exacts [hP i, hΘ]
  unfold mInt
  split_ifs with h
  · unfold integralWith
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun S _ =>
      ((integrableOn_weight A h.some _ g (mIntegrableCont A _ (hpot S) g hg) j).const_mul _)]
    refine setIntegral_congr_fun (A.chart j).open_target.measurableSet fun y hy => ?_
    rw [locDens_expand A Θ P hΘ hP j hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    ring
  · simp
end ReciprocityTheory.AnForm.P
