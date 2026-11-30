-- Prove2me | solution 1 for GlobalTheory.Mean4O.LogTail.dens_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:20:25.9452+00:00
-- url     : https://prove2.me/submissions/e60f0dd4-0aa2-4146-a306-d2d348ef8c32

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_6b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecayStatement
import Definitions.hex_cf.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistributionStatement
import Definitions.hex_4d.hex_c2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntA
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExists
import Theorems.hex_b2.hex_8a.Thm_GlobalTheory_Mean4O_LogTail_dens_base
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_78.hex_91.Thm_ReciprocityTheory_AnForm_M_maDens_continuousOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.LogTail
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.Mean4O.LogTail
theorem _root_.solution {A : FinHolAtlas e X} {Z : Set X} (hZ : IsClosed Z) {Φ : Fin e → LocPot X}
    (hΦ : ∀ i, PotOff A Z (Φ i)) (j : Fin A.n) :
    ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Zᶜ) := by
  intro y0 hy0
  apply ContinuousAt.continuousWithinAt
  have hVo : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹'
      ((⋂ i, (Φ i).U ((A.chart j).symm y0)) ∩ Zᶜ)) :=
    (A.chart j).isOpen_inter_preimage_symm
      ((isOpen_iInter_of_finite fun i => (Φ i).isOpen_U _).inter hZ.isOpen_compl)
  have hy0V : y0 ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹'
      ((⋂ i, (Φ i).U ((A.chart j).symm y0)) ∩ Zᶜ) :=
    ⟨hy0.1, Set.mem_iInter.2 fun i => (Φ i).mem_U _, hy0.2⟩
  have heq : maDens (fun i y' => (Φ i).φ ((A.chart j).symm y0) ((A.chart j).symm y')) =ᶠ[nhds y0]
      locDens A Φ j := by
    filter_upwards [hVo.mem_nhds hy0V] with y hy
    exact (dens_base hZ hΦ j hy.1 hy.2.2 _ (fun i => Set.mem_iInter.1 hy.2.1 i)).symm
  refine ContinuousAt.congr ?_ heq
  refine (maDens_continuousOn _ _ hVo fun i => ?_).continuousAt (hVo.mem_nhds hy0V)
  exact (((hΦ i).1 _ j).of_le (WithTop.coe_le_coe.2 le_top)).mono
    fun y hy => ⟨hy.1, Set.mem_iInter.1 hy.2.1 i, hy.2.2⟩
end GlobalTheory.Mean4O.LogTail
