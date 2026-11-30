-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_expand_5a6e04f343a5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:12.315252+00:00
-- url     : https://prove2.me/submissions/def68259-dfe6-4554-952d-377f235dc8b2

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
import Theorems.hex_87.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_expand_08ff4dd68fa5
import Theorems.hex_bd.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mIntegrable_of_continuousOn_91329b8a5998
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas D X) (Φ : Fin D → LocPot X)
    (B : Fin D → ι → LocPot X) (hB : ∀ k o, IsPotential A (B k o)) (x : ι → ℝ)
    (hΦ : ∀ k b z, (Φ k).φ b z = ∑ o, x o * (B k o).φ b z) (g : X → ℝ) (w : ι → X → ℝ)
    (hw : ∀ o j, ContinuousOn (fun y => w o ((A.chart j).symm y)) (A.chart j).target)
    (hg : ∀ p, g p = ∑ o, x o * w o p) :
    mInt A Φ g =
      ∑ o, ∑ σ : Fin D → ι, (x o * ∏ k, x (σ k)) * mInt A (fun k => B k (σ k)) (w o) := by
  unfold mInt
  split_ifs with h
  · unfold integralWith
    have hI : ∀ (o : ι) (σ : Fin D → ι) (j : Fin A.n), IntegrableOn (fun y =>
        h.some.χ j ((A.chart j).symm y) * w o ((A.chart j).symm y) *
          locDens A (fun k => B k (σ k)) j y) (A.chart j).target := fun o σ j =>
      ReciprocityTheory.AnForm.M.integrableOn_weight A h.some _ _
        (mIntegrable_of_continuousOn A _ (fun k => hB k (σ k)) _ (hw o)) j
    have hj : ∀ j, ∫ y in (A.chart j).target,
        h.some.χ j ((A.chart j).symm y) * g ((A.chart j).symm y) * locDens A Φ j y =
        ∑ o, ∑ σ : Fin D → ι, (x o * ∏ k, x (σ k)) * ∫ y in (A.chart j).target,
          h.some.χ j ((A.chart j).symm y) * w o ((A.chart j).symm y) *
            locDens A (fun k => B k (σ k)) j y := by
      intro j
      calc ∫ y in (A.chart j).target,
            h.some.χ j ((A.chart j).symm y) * g ((A.chart j).symm y) * locDens A Φ j y
          = ∫ y in (A.chart j).target, ∑ o, ∑ σ : Fin D → ι, (x o * ∏ k, x (σ k)) *
              (h.some.χ j ((A.chart j).symm y) * w o ((A.chart j).symm y) *
                locDens A (fun k => B k (σ k)) j y) := by
            refine setIntegral_congr_fun (A.chart j).open_target.measurableSet fun y hy => ?_
            rw [hg, locDens_expand A Φ B hB x hΦ j hy, mul_assoc, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            ring
        _ = _ := by
            rw [integral_finsetSum _ fun o _ =>
              integrable_finsetSum _ fun σ _ => (hI o σ j).const_mul _]
            refine Finset.sum_congr rfl fun o _ => ?_
            rw [integral_finsetSum _ fun σ _ => (hI o σ j).const_mul _]
            refine Finset.sum_congr rfl fun σ _ => ?_
            exact integral_const_mul _ _
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.mul_sum]
  · simp
end GroundTheory.Heights₂.Heights.AnalyticLimit
