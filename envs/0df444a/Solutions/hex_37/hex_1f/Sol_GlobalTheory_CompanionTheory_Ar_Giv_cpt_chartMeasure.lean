-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_chartMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:33:53.432061+00:00
-- url     : https://prove2.me/submissions/5395a37b-c19d-4fe2-9b32-c102bd000ef7

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_62.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_chart_piece
import Theorems.hex_38.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset_target
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_compact
import Theorems.hex_ae.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptW_continuousOn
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
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A)
    (Φ : Fin e → LocPot X) {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U) (j : Fin A.n)
    (hc : ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {G : X → ℝ} (hG : Measurable G) (hGK : ∀ x, x ∉ K → G x = 0) :
    (Integrable G (chartMeasure A P Φ j) ↔
      IntegrableOn (fun y => G ((A.chart j).symm y) * max (cptW A P Φ j y) 0) (cptSet A P K j)) ∧
    ∫ x, G x ∂chartMeasure A P Φ j =
      ∫ y in cptSet A P K j, G ((A.chart j).symm y) * max (cptW A P Φ j y) 0 := by
  have key := cpt_chart_piece (w := cptW A P Φ j) (s := (A.chart j).symm) (G := G)
    (T := (A.chart j).target) (C := cptSet A P K j)
    (O := (A.chart j).target ∩ (A.chart j).symm ⁻¹' (tsupport (P.χ j))ᶜ)
    (A.chart j).open_target (A.chart j).continuousOn_symm
    ((A.chart j).isOpen_inter_preimage_symm (isClosed_tsupport _).isOpen_compl).measurableSet
    (cptSet_compact A P hK j).measurableSet (cptSet_subset_target A P K j)
    (cptW_continuousOn A P Φ hKU j hc)
    (by
      rintro y ⟨-, -, hy⟩
      have h0 : P.χ j ((A.chart j).symm y) = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [cptW, h0])
    hG
    (by
      intro y hy hyO hyC
      by_contra hne
      have hxK : (A.chart j).symm y ∈ K := by
        by_contra h
        exact hne (hGK _ h)
      have hxs : (A.chart j).symm y ∈ tsupport (P.χ j) := by
        by_contra h
        exact hyO ⟨hy, h⟩
      exact hyC ⟨_, ⟨hxK, hxs⟩, (A.chart j).right_inv hy⟩)
  exact key
end GlobalTheory.CompanionTheory.Ar.Giv
