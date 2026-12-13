-- Prove2me | solution 1 for RefractedLevy2010.Bridges.strictDownJumpDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:11:08.452999+00:00
-- url     : https://prove2.me/submissions/23070e1d-a029-49de-99e4-41fc00e3cb2b

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_27.hex_f3.Thm_RefractedLevy2010_Bridges_refractedStrictPassageStoppingTimes
import Theorems.hex_72.hex_54.Thm_RefractedLevy2010_Bridges_predictablePrestate
import Theorems.hex_9f.hex_3b.Thm_RefractedLevy2010_Bridges_unboundedJumpCompensation
import Theorems.hex_72.hex_03.Thm_RefractedLevy2010_Bridges_strictRuinJumpPayoff
import Theorems.hex_ed.hex_1c.Thm_RefractedLevy2010_Bridges_prestateLebesgueAE
import Theorems.hex_22.hex_96.Thm_RefractedLevy2010_Bridges_occupationRewardByDensity
import Theorems.hex_69.hex_80.Thm_AvramDividend_Classical_avram_wave3_04_inclusiveSurvival_stronglyPredictable

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

private theorem positiveClockNoAtom (t : ℝ≥0) : positiveTimeLebesgue {t} = 0 := by
  unfold positiveTimeLebesgue
  rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton _),
    Measure.restrict_apply (measurable_real_toNNReal (measurableSet_singleton _))]
  apply measure_mono_null (t := {((t : ℝ))})
  · rintro r ⟨hr,hr0⟩
    have he : r.toNNReal = t := hr
    exact mem_singleton_iff.mpr (by
      simpa only [Real.coe_toNNReal _ (mem_Ici.mp hr0)] using congrArg (fun s : ℝ≥0 => (s : ℝ)) he)
  · simp

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) [𝓕.IsRightContinuous]
    [SFinite (X.ν.restrict (Iio (0 : ℝ)))]
    (U : ℝ≥0 → Ω → ℝ) (hU : Adapted 𝓕 U) (hR : Regular U)
    (a : ℝ) (ha : 0 < a) (h0 : ∀ ω, 0 ≤ U 0 ω)
    (hJ : ∀ᵐ ω ∂P, ∀ t > 0, U t ω-leftValue U t ω =
      X.X t ω-Function.leftLim (fun s => X.X s ω) t)
    (q : ℝ) (d : ℝ → ℝ)
    (hD : HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω)) d)
    (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g) (hfg : ∀ y, 0 ≤ f y ∧ 0 ≤ g y) :
    (∫⁻ ω, if lower U 0 ω < upper U a ω ∧ U (lower U 0 ω).toNNReal ω < 0 then
      ENNReal.ofReal (Real.exp (-q*(lower U 0 ω).toReal)*f (U (lower U 0 ω).toNNReal ω)*
        g (leftValue U (lower U 0 ω).toNNReal ω)) else 0 ∂P) =
      ∫⁻ y, ENNReal.ofReal (d y) *
        (∫⁻ z in Iio (0 : ℝ), if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0 ∂X.ν) := by
  classical
  letI := X.isProbability
  let ν := X.ν.restrict (Iio (0 : ℝ))
  let μ := positiveTimeLebesgue
  haveI : SFinite μ := by unfold μ positiveTimeLebesgue; infer_instance
  letI : SFinite ν := inferInstanceAs (SFinite (X.ν.restrict (Iio (0 : ℝ))))
  let τ (ω : Ω) := min (lower U 0 ω) (upper U a ω)
  have hStop : IsStoppingTime 𝓕 τ :=
    (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hR 0).2.min
      (RefractedLevy2010.Bridges.refractedStrictPassageStoppingTimes 𝓕 U hU hR a).1
  have hTm : Measurable τ := hStop.measurable.mono hStop.measurableSpace_le le_rfl
  let Y (p : ℝ≥0 × Ω) := leftValue U p.1 p.2
  have hYm : Measurable[𝓕.predictable] Y :=
    RefractedLevy2010.Bridges.predictablePrestate 𝓕 U hU hR
  let m : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  let m' : MeasurableSpace ((ℝ≥0 × Ω) × ℝ) := m.prod inferInstance
  let mtime (t : ℝ≥0) := ENNReal.ofReal (Real.exp (-q*(t : ℝ)))
  let R (y z : ℝ) : ℝ≥0∞ := if y+z < 0 then ENNReal.ofReal (f (y+z)*g y) else 0
  let W (y : ℝ) := ∫⁻ z, R y z ∂ν
  have hRm : Measurable (Function.uncurry R) :=
    (((hf.comp (measurable_fst.add measurable_snd)).mul (hg.comp measurable_fst)).ennreal_ofReal).ite
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const) measurable_const
  have hW : Measurable W := hRm.lintegral_prod_right'
  let H (p : (ℝ≥0 × Ω) × ℝ) := if (p.1.1 : ℝ≥0∞) ≤ τ p.1.2 then
    mtime p.1.1 * R (Y p.1) p.2 else 0
  have hFst : Measurable[m] (fun p : ℝ≥0 × Ω => p.1) := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := m
    apply measurable_of_Ioi
    intro y
    rw [show (fun p : ℝ≥0 × Ω => p.1) ⁻¹' Ioi y = Ioi y ×ˢ (univ : Set Ω) by ext p; simp]
    exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := y) MeasurableSet.univ
  have hIncl : MeasurableSet[m] {p : ℝ≥0 × Ω | (p.1 : ℝ≥0∞) ≤ τ p.2} := by
    have H := (avram_wave3_04_inclusiveSurvival_stronglyPredictable τ hStop).measurable
    have H' : MeasurableSet[m] {p : ℝ≥0 × Ω |
        (if (p.1 : ℝ≥0∞) ≤ τ p.2 then (1 : ℝ) else 0) = 1} :=
      measurableSet_eq_fun H measurable_const
    simpa only [ite_eq_left_iff,zero_ne_one,imp_false,not_not] using H'
  have hClock : Measurable mtime :=
    (measurable_const.mul NNReal.continuous_coe.measurable).exp.ennreal_ofReal
  have hHpred : Measurable[m'] H := by
    letI : MeasurableSpace (ℝ≥0 × Ω) := m
    exact ((hClock.comp (hFst.comp measurable_fst)).mul
      (hRm.comp ((hYm.comp measurable_fst).prodMk measurable_snd))).ite
        (hIncl.preimage measurable_fst) measurable_const
  let mStd := @Prod.instMeasurableSpace ℝ≥0 Ω inferInstance mΩ
  have hLe : m ≤ mStd := by
    apply MeasurableSpace.generateFrom_le
    rintro E (⟨A,hA,rfl⟩ | ⟨t,A,hA,rfl⟩)
    · exact (measurableSet_singleton (0 : ℝ≥0)).prod (𝓕.le 0 A hA)
    · exact (measurableSet_Ioi (a := t)).prod (𝓕.le t A hA)
  have hYstd : Measurable[mStd] Y := hYm.mono hLe le_rfl
  let mMarkStd := @Prod.instMeasurableSpace (ℝ≥0 × Ω) ℝ mStd inferInstance
  have hH : Measurable[mMarkStd] H :=
    ((hClock.comp (measurable_fst.comp measurable_fst)).mul
      (hRm.comp ((hYstd.comp measurable_fst).prodMk measurable_snd))).ite
        (measurableSet_le (ENNReal.continuous_coe.measurable.comp (measurable_fst.comp measurable_fst))
          (hTm.comp (measurable_snd.comp measurable_fst))) measurable_const
  have hRc : 𝓕.rightCont = 𝓕 := Filtration.IsRightContinuous.eq
  have hHrc : Measurable[𝓕.rightCont.predictable.prod (inferInstance : MeasurableSpace ℝ)] H := by
    rwa [hRc]
  let NX (ω : Ω) : Measure (ℝ≥0 × ℝ) :=
    ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω-
      Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map
      (fun t : ℝ≥0 => (t,X.X t ω-Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
  have hComp := RefractedLevy2010.Bridges.unboundedJumpCompensation X H hHrc hH
  change (∫⁻ ω, ∫⁻ p,H ((p.1,ω),p.2) ∂NX ω ∂P) =
    ∫⁻ ω, ∫⁻ t, ∫⁻ z,H ((t,ω),z) ∂ν ∂μ ∂P at hComp
  have hLH : (∫⁻ ω, ∫⁻ p,H ((p.1,ω),p.2) ∂NX ω ∂P) =
      ∫⁻ ω, if lower U 0 ω < upper U a ω ∧ U (lower U 0 ω).toNNReal ω < 0 then
        ENNReal.ofReal (Real.exp (-q*(lower U 0 ω).toReal)*f (U (lower U 0 ω).toNNReal ω)*
          g (leftValue U (lower U 0 ω).toNNReal ω)) else 0 ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hJ] with ω hω
    let L (t : ℝ≥0) := Y (t,ω)
    let Δ (t : ℝ≥0) := X.X t ω-Function.leftLim (fun s => X.X s ω) t
    have hLm : Measurable L := hYstd.comp (measurable_id.prodMk measurable_const)
    have hΔm : Measurable Δ := by
      have hXjoint := rightContinuous_measurable_sections_joint_evaluation X.X
        (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
      have hXR : Regular (baseProcess X 0) := by
        have he : baseProcess X 0 = X.X := by funext t w; simp [baseProcess]
        rw [he]
        exact ⟨hXjoint,X.rightCont,X.leftLim⟩
      have hmY := RefractedLevy2010.Bridges.predictablePrestate 𝓕 (baseProcess X 0)
        (fun t => measurable_const.add (X.adapted t)) hXR
      have hh : Measurable (fun t : ℝ≥0 => leftValue (baseProcess X 0) t ω) :=
        (hmY.mono hLe le_rfl).comp (measurable_id.prodMk measurable_const)
      have he (t : ℝ≥0) : leftValue (baseProcess X 0) t ω = Function.leftLim (fun s => X.X s ω) t := by
        by_cases h0 : t = 0
        · subst t
          rw [leftLim_eq_of_isBot (fun _ : ℝ≥0 => zero_le : IsBot (0 : ℝ≥0))]
          simp [leftValue,baseProcess]
        · haveI : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0,pos_iff_ne_zero.mpr h0⟩
          obtain ⟨l,hl⟩ := X.leftLim ω t (pos_iff_ne_zero.mpr h0)
          simp only [leftValue,if_neg h0,baseProcess,zero_add,hl.liminf_eq,leftLim_eq_of_tendsto hl]
      have hxpart : Measurable (fun t => X.X t ω) :=
        hXjoint.comp (measurable_id.prodMk measurable_const)
      have hlpart : Measurable (fun t => Function.leftLim (fun s => X.X s ω) t) := by
        simpa only [he] using hh
      exact hxpart.sub hlpart
    have H' := RefractedLevy2010.Bridges.strictRuinJumpPayoff U ω a ha (h0 ω) (hR.2.1 ω) (hR.2.2 ω)
      L hLm Δ hΔm (fun _ _ => rfl) (fun t ht => by
        change leftValue U t ω+Δ t = U t ω
        have H := hω t ht
        dsimp [Δ]
        linarith) ⊤ q f g hf hg
    dsimp only at H'
    simp only [le_top,true_and,L,Y] at H'
    rw [← H']
    apply lintegral_congr
    intro p
    have h1 : 0 ≤ Real.exp (-q*(p.1 : ℝ)) := (Real.exp_pos _).le
    by_cases hτ : (p.1 : ℝ≥0∞) ≤ lower U 0 ω ∧ (p.1 : ℝ≥0∞) ≤ upper U a ω <;>
      by_cases hneg : leftValue U p.1 ω+p.2 < 0 <;>
      simp [H,τ,R,Y,L,mtime,le_min_iff,hτ,hneg,mul_assoc]
    have h1' : 0 ≤ Real.exp (-(q*(p.1 : ℝ))) := (Real.exp_pos _).le
    rw [ENNReal.ofReal_mul h1']
  rw [← hLH,hComp]
  have Hcomp : (∫⁻ ω, ∫⁻ t, ∫⁻ z,H ((t,ω),z) ∂ν ∂μ ∂P) =
      ∫⁻ ω, ∫⁻ t : ℝ≥0, if (t : ℝ≥0∞) < τ ω then mtime t * W (U t ω) else 0 ∂μ ∂P := by
    apply lintegral_congr
    intro ω
    apply lintegral_congr_ae
    letI : NullSingletonClass μ := ⟨positiveClockNoAtom⟩
    have hne : ∀ᵐ t : ℝ≥0 ∂μ, (t : ℝ≥0∞) ≠ τ ω := by
      by_cases ht : τ ω = ⊤
      · exact Eventually.of_forall fun t => by simp [ht]
      · have he : {t : ℝ≥0 | ¬ (t : ℝ≥0∞) ≠ τ ω} = {(τ ω).toNNReal} := by
          ext t
          simp only [not_ne_iff,mem_ofPred_eq,mem_singleton_iff]
          rw [← ENNReal.coe_toNNReal ht,ENNReal.coe_inj]
          simp
        exact ae_iff.mpr (by rw [he]; exact positiveClockNoAtom _)
    filter_upwards [RefractedLevy2010.Bridges.prestateLebesgueAE U ω (hR.2.1 ω) (hR.2.2 ω),hne] with t ht hneq
    by_cases hlt : (t : ℝ≥0∞) < τ ω
    · have heq : (fun z => H ((t,ω),z)) = fun z => mtime t * R (U t ω) z := by
        funext z
        simp only [H,if_pos hlt.le,Y,ht]
      have hSec : Measurable (R (U t ω)) := hRm.comp (measurable_const.prodMk measurable_id)
      rw [heq,if_pos hlt,lintegral_const_mul _ hSec]
    · have hn : ¬ (t : ℝ≥0∞) ≤ τ ω := fun h => hlt (lt_of_le_of_ne h hneq)
      simp [H,hn,hlt]
  rw [Hcomp]
  have hSwap : Measurable (fun p : Ω × ℝ≥0 => if (p.2 : ℝ≥0∞) < τ p.1 then
      mtime p.2 * W (U p.2 p.1) else 0) :=
    ((hClock.comp measurable_snd).mul (hW.comp (hR.1.comp measurable_swap))).ite
      (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_snd)
        (hTm.comp measurable_fst)) measurable_const
  rw [lintegral_lintegral_swap hSwap.aemeasurable]
  exact RefractedLevy2010.Bridges.occupationRewardByDensity P U hR.1 q τ hTm d hD W hW
