-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.locDens_sumPot_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:25:25.977805+00:00
-- url     : https://prove2.me/submissions/567e7bea-3af5-4cba-a8e1-67b469bc6709

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Theorems.hex_8a.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_PB_hessC_finset_sum_mul
import Theorems.hex_3f.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_PB_mdisc_sum_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    {σ : Type} [Fintype σ] (P : σ → LocPot X) (c : Fin e → σ → ℝ) (j : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart j).target)
    (hC : ∀ a, IsTwiceDifferentiableAt A (P a) ((A.chart j).symm y)) :
    locDens A (fun i => sumPot (c i) P) j y =
      ∑ w : Fin e → σ, (∏ i, c i (w i)) * locDens A (fun i => P (w i)) j y := by
  classical
  have hf : ∀ a, ContDiffAt ℝ 2
      (fun y' => (P a).φ ((A.chart j).symm y) ((A.chart j).symm y')) y := by
    intro a
    have := hC a j ((A.chart j).map_target hy)
    rwa [(A.chart j).right_inv hy] at this
  have hH : ∀ i, hessC (fun y' => (sumPot (c i) P).φ ((A.chart j).symm y) ((A.chart j).symm y')) y =
      ∑ a, ((c i a : ℝ) : ℂ) •
        hessC (fun y' => (P a).φ ((A.chart j).symm y) ((A.chart j).symm y')) y := fun i =>
    hessC_finset_sum_mul Finset.univ (c i) _ y hf
  simp only [locDens, maDens, hH]
  rw [mdisc_sum_smul, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Complex.ofReal_prod, Complex.re_ofReal_mul]
  ring
end GlobalTheory.CompanionTheory.Ar.PB
