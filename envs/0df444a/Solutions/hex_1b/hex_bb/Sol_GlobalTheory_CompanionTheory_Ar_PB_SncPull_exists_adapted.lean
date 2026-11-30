-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.SncPull.exists_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:35:13.146131+00:00
-- url     : https://prove2.me/submissions/7d5fec07-d41a-4645-b41d-172f2e85c2a4

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_71.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompatibleChartProductProjectionStatement
import Definitions.hex_73.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsSncAdaptedChartAtPointStatement
import Definitions.hex_f7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedChartSectionFormStatement
import Definitions.hex_6e.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncAdaptedAtlasProjection
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_9d.hex_11.Thm_GlobalTheory_T_exists_snc_adapted_chart_at_point
import Theorems.hex_2e.hex_9a.Thm_GlobalTheory_T_snc_adapted_chart_section_form
import Theorems.hex_bc.hex_a1.Thm_ReciprocityTheory_AnForm_M_atlasOfCompat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.SncPull
namespace GlobalTheory.CompanionTheory.Ar.PB.SncPull
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) {nb : ℕ} {m : Fin nb → ℕ}
    {W : Fin nb → Set X} (hL : IsPotential A L) (hs : IsSection A L s) (hsnc : IsSNC A L s m W) :
    ∃ B : FinHolAtlas e X, IsAdaptedAtlas A B L s := by
  choose φ S μ v hc hx hball h0 hU hμ hv hv0 hfac using GlobalTheory.T.exists_snc_adapted_chart_at_point e X A L s nb m W hsnc
  have hb := fun x => GlobalTheory.T.snc_adapted_chart_section_form e X A L s hL hs x (φ x) (S x) (μ x) (v x) (hc x) (hball x) (hU x)
    (hμ x) (hv x) (hv0 x) (hfac x)
  choose hzero M hM using fun x => And.intro (hb x).1 (hb x).2
  have hopen : ∀ x, IsOpen ((φ x).source ∩ φ x ⁻¹' Metric.ball (0 : Fin e → ℂ) 1) := fun x =>
    (φ x).continuousOn.isOpen_inter_preimage (φ x).open_source Metric.isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen (fun x _ =>
    Set.mem_iUnion.2 ⟨x, hx x, by simp [h0 x]⟩)
  let E := t.equivFin
  have hcov : ∀ x, ∃ i : Fin t.card, x ∈ (φ (E.symm i).1).source ∧
      φ (E.symm i).1 x ∈ Metric.ball (0 : Fin e → ℂ) 1 := by
    intro x
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    refine ⟨E ⟨p, hp⟩, ?_⟩
    simpa using hxp
  obtain ⟨B, hAB, hB1, hB2⟩ := atlasOfCompat A (fun i : Fin t.card => φ (E.symm i).1)
    (fun i => hc _) (fun x => (hcov x).imp fun _ h => h.1)
  refine ⟨B, hAB, ?_, ?_, ∑ i : Fin t.card, |M (E.symm i).1|, ?_⟩
  · intro j
    obtain ⟨i, hi⟩ := hB2 j
    rw [hi]; exact hball _
  · intro x
    obtain ⟨i, hi, hi'⟩ := hcov x
    obtain ⟨j, hj⟩ := hB1 i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]; exact hi'⟩
  · intro j
    obtain ⟨i, hi⟩ := hB2 j
    refine ⟨S (E.symm i).1, μ (E.symm i).1, hμ _, ?_, ?_⟩
    · rw [hi]; exact hzero _
    · rw [hi]
      intro y hy hy'
      exact ((hM _ y hy hy').trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun i : Fin t.card => |M (E.symm i).1|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
end GlobalTheory.CompanionTheory.Ar.PB.SncPull
