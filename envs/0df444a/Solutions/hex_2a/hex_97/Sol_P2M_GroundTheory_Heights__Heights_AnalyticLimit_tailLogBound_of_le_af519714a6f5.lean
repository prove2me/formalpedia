-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:24.796135+00:00
-- url     : https://prove2.me/submissions/456a22d2-99ae-4eb7-8393-0182e69bc023

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_bc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLog
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Theorems.hex_43.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mInt_nonneg_on_bc376681ade1
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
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
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open ReciprocityTheory.AnForm.A (coordDiv)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution [CompactSpace X] [T2Space X] {Yo : Set X} (hYo : IsOpen Yo)
    {r r' : X → ℝ} (hr : ContinuousOn r Yo) (hle : ∀ x ∈ Yo, r x ≤ r' x) {T : Fin D → LocPot X}
    (hpot : ∀ i, IsPotential A (T i)) (hnn : ∀ i, FormNonneg A Yo (T i)) {CE : ℝ}
    (h : TailLogBound A Yo r' T CE) : TailLogBound A Yo r T CE := by
  intro R₀ hR₀
  obtain ⟨hI, hB⟩ := h R₀ hR₀
  have he : (1 : ℝ) ≤ R₀ := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hR₀
  set gs := (tail Yo r R₀).indicator fun x => Real.log (r x) with hgs
  set gb := (tail Yo r' R₀).indicator fun x => Real.log (r' x) with hgb
  have hg : ∀ x, 0 ≤ gs x ∧ gs x ≤ gb x := by
    intro x
    by_cases hx : x ∈ tail Yo r R₀
    · have hx' : x ∈ tail Yo r' R₀ := ⟨hx.1, hx.2.trans (hle x hx.1)⟩
      rw [hgs, hgb, indicator_of_mem hx, indicator_of_mem hx']
      exact ⟨Real.log_nonneg (he.trans hx.2),
        Real.log_le_log (by linarith [hx.2]) (hle x hx.1)⟩
    · rw [hgs, indicator_of_notMem hx]
      refine ⟨le_rfl, ?_⟩
      by_cases hx' : x ∈ tail Yo r' R₀
      · rw [hgb, indicator_of_mem hx']
        exact Real.log_nonneg (he.trans hx'.2)
      · rw [hgb, indicator_of_notMem hx']
  have hI' : MIntegrable A T gs := by
    intro k K hK hKc
    set U := (A.chart k).target ∩ (A.chart k).symm ⁻¹' Yo with hUdef
    have hU : IsOpen U := (A.chart k).isOpen_inter_preimage_symm hYo
    have hF : ContinuousOn (fun y => r ((A.chart k).symm y)) U :=
      hr.comp ((A.chart k).continuousOn_symm.mono inter_subset_left) fun y hy => hy.2
    set Ms := U ∩ (fun y => r ((A.chart k).symm y)) ⁻¹' Ici R₀ with hMs
    have hM : MeasurableSet Ms := by
      have ho := hF.isOpen_inter_preimage hU (isOpen_Iio (a := R₀))
      have e : Ms = U \ (U ∩ (fun y => r ((A.chart k).symm y)) ⁻¹' Iio R₀) := by
        ext y
        constructor
        · rintro ⟨hu, hge⟩
          exact ⟨hu, fun hm => (not_le.2 (show r ((A.chart k).symm y) < R₀ from hm.2)) (show R₀ ≤ r ((A.chart k).symm y) from hge)⟩
        · rintro ⟨hu, hn⟩
          exact ⟨hu, show R₀ ≤ r ((A.chart k).symm y) from not_lt.1 fun hlt => hn ⟨hu, hlt⟩⟩
      rw [e]
      exact hU.measurableSet.diff ho.measurableSet
    have hlog : ContinuousOn (fun y => Real.log (r ((A.chart k).symm y))) Ms :=
      (hF.mono inter_subset_left).log fun y hy => by
        have : R₀ ≤ r ((A.chart k).symm y) := hy.2
        exact (by linarith : (0 : ℝ) < _).ne'
    have hcongr : (fun y => gs ((A.chart k).symm y)) =ᵐ[volume.restrict K]
        Ms.indicator fun y => Real.log (r ((A.chart k).symm y)) := by
      refine ae_restrict_of_forall_mem hKc.measurableSet fun y hy => ?_
      have hyt := hK hy
      by_cases hc : (A.chart k).symm y ∈ tail Yo r R₀
      · show (tail Yo r R₀).indicator (fun x => Real.log (r x)) ((A.chart k).symm y) = _
        rw [indicator_of_mem hc, indicator_of_mem (show y ∈ Ms from ⟨⟨hyt, hc.1⟩, hc.2⟩)]
      · show (tail Yo r R₀).indicator (fun x => Real.log (r x)) ((A.chart k).symm y) = _
        rw [indicator_of_notMem hc,
          indicator_of_notMem (show y ∉ Ms from fun hm => hc ⟨hm.1.2, hm.2⟩)]
    have hmeas : AEStronglyMeasurable
        (fun y => gs ((A.chart k).symm y) * ReciprocityTheory.AnForm.M.locDens A T k y) (volume.restrict K) :=
      (((aestronglyMeasurable_indicator_iff hM).2 (hlog.aestronglyMeasurable hM)).congr
        hcongr.symm).mul
        (((ReciprocityTheory.AnForm.M.locDensCont A T hpot k).mono hK).aestronglyMeasurable hKc.measurableSet)
    refine (hI k K hK hKc).norm.mono' hmeas (ae_of_all _ fun y => ?_)
    simp only [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (hg _).1, Real.norm_of_nonneg ((hg _).1.trans (hg _).2)]
    exact (hg _).2
  refine ⟨hI', ?_⟩
  have hlin := ReciprocityTheory.AnForm.M.mIntLinear A T hpot (-1) gs gb hI' hI
  have h0 := SystemIndependence.mInt_nonneg_on A Yo T hpot hnn (fun x => -1 * gs x + gb x)
    (fun x => by linarith [hg x]) (fun x hx => by
      rw [hgs, hgb, indicator_of_notMem (fun h => hx h.1), indicator_of_notMem (fun h => hx h.1)]
      ring)
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
