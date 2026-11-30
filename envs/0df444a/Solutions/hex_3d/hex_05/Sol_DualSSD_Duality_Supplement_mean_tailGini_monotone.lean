-- Prove2me | solution 1 for DualSSD.Duality.Supplement.mean_tailGini_monotone
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:24:36.183646+00:00
-- url     : https://prove2.me/submissions/c07e6c58-b64c-42d1-bd5d-05c66660eb74

import Mathlib
import Definitions.hex_36.hex_15.Def_DualSSD_MeanRisk_gini

open DualSSD

open MeasureTheory

/-- Proposition 4.6, p. 72: tail-Gini 1-consistency on all of L1, including p=1. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (hX : Integrable X P) (hY : Integrable Y P)
    (p : ℝ) (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hXY : DualSSD.Shared.SSD P X Y) :
    DualSSD.MeanRisk.mean P Y - DualSSD.MeanRisk.tailGini P Y p ≤
      DualSSD.MeanRisk.mean P X - DualSSD.MeanRisk.tailGini P X p := by
        have galois : ∀ (F : ℝ → ℝ), Monotone F → (∀ x, ContinuousWithinAt F (Set.Ici x) x) →
            Filter.Tendsto F Filter.atBot (nhds 0) → Filter.Tendsto F Filter.atTop (nhds 1) →
            ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ ξ, sInf {η | t ≤ F η} ≤ ξ ↔ t ≤ F ξ := by
          intro F hmono hrc hbot htop t ht ξ
          have hne : ({η | t ≤ F η} : Set ℝ).Nonempty := by
            obtain ⟨b, hb⟩ := Filter.eventually_atTop.mp (htop.eventually (Ioi_mem_nhds ht.2))
            exact ⟨b, (hb b le_rfl).le⟩
          have hbdd : BddBelow ({η | t ≤ F η} : Set ℝ) := by
            obtain ⟨b, hb⟩ := Filter.eventually_atBot.mp (hbot.eventually (Iio_mem_nhds ht.1))
            refine ⟨b, fun η hη => ?_⟩
            by_contra hlt
            push Not at hlt
            have h1 : F η < t := hb η hlt.le
            have h2 : t ≤ F η := hη
            linarith
          constructor
          · intro h
            set q := sInf {η | t ≤ F η}
            have hq : t ≤ F q := by
              have hev : ∀ᶠ x in nhdsWithin q (Set.Ioi q), t ≤ F x := by
                filter_upwards [self_mem_nhdsWithin] with x hx
                obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hne (show sInf {η | t ≤ F η} < x from hx)
                exact le_trans ha (hmono hax.le)
              have hc : Filter.Tendsto F (nhdsWithin q (Set.Ioi q)) (nhds (F q)) :=
                ((hrc q).mono Set.Ioi_subset_Ici_self).tendsto
              exact ge_of_tendsto hc hev
            exact le_trans hq (hmono h)
          · intro h
            exact csInf_le hbdd h
        have key : ∀ Z : Ω → ℝ, Integrable Z P →
            IntegrableOn (DualSSD.MeanRisk.leftQuantile P Z) (Set.Ioo 0 1) ∧
            (∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ η, α * η - DualSSD.Shared.secondPerformance P Z η ≤
              DualSSD.MeanRisk.secondQuantileR P Z α) ∧
            (∀ α ∈ Set.Ioo (0:ℝ) 1, ∃ q, DualSSD.MeanRisk.secondQuantileR P Z α =
              α * q - DualSSD.Shared.secondPerformance P Z q) := by
          intro Z hZ
          set μ : Measure ℝ := P.map Z with hμdef
          have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hZ.aemeasurable
          set F : ℝ → ℝ := (ProbabilityTheory.cdf μ : ℝ → ℝ) with hFdef
          have hFeq : ∀ ξ, DualSSD.Shared.distFun P Z ξ = F ξ := by
            intro ξ
            rw [hFdef, ProbabilityTheory.cdf_eq_real, DualSSD.Shared.distFun, measureReal_def,
              measureReal_def, Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Iic]
            rfl
          set Q := DualSSD.MeanRisk.leftQuantile P Z with hQdef
          have hQgal : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ ξ, Q t ≤ ξ ↔ t ≤ F ξ := by
            intro t ht ξ
            have : Q t = sInf {η | t ≤ F η} := by
              simp only [hQdef, DualSSD.MeanRisk.leftQuantile, hFeq]
            rw [this]
            exact galois F (ProbabilityTheory.monotone_cdf μ)
              (fun x => (ProbabilityTheory.cdf μ).right_continuous x)
              (ProbabilityTheory.tendsto_cdf_atBot μ) (ProbabilityTheory.tendsto_cdf_atTop μ) t ht ξ
          have hQmono : MonotoneOn Q (Set.Ioo 0 1) := by
            intro s hs t ht hst
            rw [hQgal s hs]
            exact le_trans hst ((hQgal t ht (Q t)).mp le_rfl)
          have hQmeas : AEMeasurable Q (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
            aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hQmono
          set ν : Measure ℝ := volume.restrict (Set.Ioo (0:ℝ) 1) with hνdef
          have hpush : μ = ν.map Q := by
            apply Measure.ext_of_Iic
            intro a
            rw [Measure.map_apply_of_aemeasurable hQmeas measurableSet_Iic,
              Measure.restrict_apply' measurableSet_Ioo]
            have hset : Q ⁻¹' Set.Iic a ∩ Set.Ioo 0 1 = Set.Ioo 0 1 ∩ Set.Iic (F a) := by
              ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨h2, (hQgal t h2 a).mp h1⟩
              · rintro ⟨h1, h2⟩; exact ⟨(hQgal t h1 a).mpr h2, h1⟩
            rw [hset]
            have hFa : μ (Set.Iic a) = ENNReal.ofReal (F a) := by
              rw [hFdef, ProbabilityTheory.cdf_eq_real, measureReal_def,
                ENNReal.ofReal_toReal (measure_ne_top _ _)]
            rw [hFa]
            have h0 : 0 ≤ F a := ProbabilityTheory.cdf_nonneg μ a
            have h1 : F a ≤ 1 := ProbabilityTheory.cdf_le_one μ a
            apply le_antisymm
            · calc ENNReal.ofReal (F a) = volume (Set.Ioo 0 (F a)) := by rw [Real.volume_Ioo]; simp
                _ ≤ _ := measure_mono (by
                    intro t ht
                    exact ⟨⟨ht.1, lt_of_lt_of_le ht.2 h1⟩, Set.mem_Iic.mpr ht.2.le⟩)
            · calc volume (Set.Ioo 0 1 ∩ Set.Iic (F a)) ≤ volume (Set.Icc 0 (F a)) :=
                  measure_mono (by
                    intro t ht
                    exact ⟨ht.1.1.le, ht.2⟩)
                _ = _ := by rw [Real.volume_Icc]; simp
          have hQint : IntegrableOn Q (Set.Ioo 0 1) := by
            have h1 : Integrable id μ := by
              rw [hμdef, integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable]; exact hZ
            rw [hpush, integrable_map_measure (by rw [← hpush]; exact aestronglyMeasurable_id) hQmeas] at h1
            exact h1
          have hF2 : ∀ η, DualSSD.Shared.secondPerformance P Z η = ∫ t in Set.Ioo 0 1, max (η - Q t) 0 := by
            intro η
            have hFmeas : Measurable F := (ProbabilityTheory.monotone_cdf μ).measurable
            have hlhs : DualSSD.Shared.secondPerformance P Z η =
                (∫⁻ ξ in Set.Iic η, μ (Set.Iic ξ)).toReal := by
              rw [DualSSD.Shared.secondPerformance, integral_eq_lintegral_of_nonneg_ae]
              · congr 1
                apply lintegral_congr
                intro ξ
                rw [hFeq, hFdef]
                rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
                  ENNReal.ofReal_toReal (measure_ne_top _ _)]
              · exact Filter.Eventually.of_forall (fun ξ => by
                  rw [hFeq]; exact ProbabilityTheory.cdf_nonneg μ ξ)
              · exact (hFmeas.aestronglyMeasurable).congr
                  (Filter.Eventually.of_forall fun ξ => (hFeq ξ).symm)
            have hswap : ∫⁻ ξ in Set.Iic η, μ (Set.Iic ξ) = ∫⁻ x, ENNReal.ofReal (η - x) ∂μ := by
              have h1 : ∀ ξ, μ (Set.Iic ξ) = ∫⁻ x, (Set.Iic ξ).indicator 1 x ∂μ := fun ξ =>
                (lintegral_indicator_one measurableSet_Iic).symm
              simp_rw [h1]
              rw [lintegral_lintegral_swap]
              · apply lintegral_congr; intro x
                have : ∀ ξ, (Set.Iic ξ).indicator (1 : ℝ → ENNReal) x = (Set.Ici x).indicator 1 ξ := by
                  intro ξ; simp [Set.indicator]
                simp_rw [this]
                rw [lintegral_indicator_one measurableSet_Ici, Measure.restrict_apply measurableSet_Ici,
                  Set.Ici_inter_Iic, Real.volume_Icc]
              · apply Measurable.aemeasurable
                have : Function.uncurry (fun ξ x => (Set.Iic ξ).indicator (1 : ℝ → ENNReal) x) =
                    {q : ℝ × ℝ | q.2 ≤ q.1}.indicator 1 := by
                  ext ⟨a, b⟩; simp [Set.indicator, Function.uncurry]
                rw [this]
                exact measurable_one.indicator (measurableSet_le measurable_snd measurable_fst)
            have hmap : ∫⁻ x, ENNReal.ofReal (η - x) ∂μ = ∫⁻ t, ENNReal.ofReal (η - Q t) ∂ν := by
              rw [hpush, lintegral_map' _ hQmeas]
              exact (ENNReal.measurable_ofReal.comp (measurable_const.sub measurable_id)).aemeasurable
            have hrhs : ∫ t in Set.Ioo 0 1, max (η - Q t) 0 = (∫⁻ t, ENNReal.ofReal (η - Q t) ∂ν).toReal := by
              rw [integral_eq_lintegral_of_nonneg_ae]
              · congr 1
                apply lintegral_congr
                intro t
                rcases le_total (η - Q t) 0 with h | h
                · simp [max_eq_right h, ENNReal.ofReal_of_nonpos h]
                · simp [max_eq_left h]
              · exact Filter.Eventually.of_forall (fun t => le_max_right _ _)
              · exact ((hQmeas.const_sub η).max aemeasurable_const).aestronglyMeasurable
            rw [hlhs, hswap, hmap, hrhs]
          have hK1 : ∀ α ∈ Set.Ioo (0:ℝ) 1, ∀ η, α * η - DualSSD.Shared.secondPerformance P Z η ≤
              DualSSD.MeanRisk.secondQuantileR P Z α := by
            intro α hα η
            have hsub : Set.Ioc 0 α ⊆ Set.Ioo (0:ℝ) 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hα.2⟩
            have hQα : IntegrableOn Q (Set.Ioc 0 α) := hQint.mono_set hsub
            have hS : DualSSD.MeanRisk.secondQuantileR P Z α = ∫ t in Set.Ioc 0 α, Q t := by
              rw [DualSSD.MeanRisk.secondQuantileR, intervalIntegral.integral_of_le hα.1.le]
            have hlin : ∫ t in Set.Ioc 0 α, (η - Q t) = α * η - DualSSD.MeanRisk.secondQuantileR P Z α := by
              rw [integral_sub (integrable_const η) hQα, setIntegral_const, hS]
              simp [hα.1.le]
            have hpos : IntegrableOn (fun t => max (η - Q t) 0) (Set.Ioo 0 1) := ((integrable_const η).sub hQint).pos_part
            have hm1 : ∫ t in Set.Ioc 0 α, (η - Q t) ≤ ∫ t in Set.Ioc 0 α, max (η - Q t) 0 :=
              setIntegral_mono ((integrable_const η).sub hQα) (hpos.mono_set hsub)
                (fun t => le_max_left _ _)
            have hm2 : ∫ t in Set.Ioc 0 α, max (η - Q t) 0 ≤ ∫ t in Set.Ioo 0 1, max (η - Q t) 0 :=
              setIntegral_mono_set hpos (Filter.Eventually.of_forall (fun t => le_max_right _ _))
                hsub.eventuallyLE
            rw [hF2 η]
            linarith
          have hK2 : ∀ α ∈ Set.Ioo (0:ℝ) 1, ∃ q, DualSSD.MeanRisk.secondQuantileR P Z α =
              α * q - DualSSD.Shared.secondPerformance P Z q := by
            intro α hα
            refine ⟨Q α, ?_⟩
            have hsub : Set.Ioc 0 α ⊆ Set.Ioo (0:ℝ) 1 := fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 hα.2⟩
            have hQα : IntegrableOn Q (Set.Ioc 0 α) := hQint.mono_set hsub
            have hS : DualSSD.MeanRisk.secondQuantileR P Z α = ∫ t in Set.Ioc 0 α, Q t := by
              rw [DualSSD.MeanRisk.secondQuantileR, intervalIntegral.integral_of_le hα.1.le]
            have hlin : ∫ t in Set.Ioc 0 α, (Q α - Q t) = α * Q α - DualSSD.MeanRisk.secondQuantileR P Z α := by
              rw [integral_sub (integrable_const _) hQα, setIntegral_const, hS]
              simp [hα.1.le]
            have heq : ∫ t in Set.Ioo 0 1, max (Q α - Q t) 0 = ∫ t in Set.Ioc 0 α, (Q α - Q t) := by
              rw [setIntegral_congr_fun measurableSet_Ioo
                (g := (Set.Ioc 0 α).indicator (fun t => Q α - Q t))]
              · rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
                  Set.inter_eq_left.mpr hsub]
              · intro t ht
                by_cases htα : t ≤ α
                · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 α from ⟨ht.1, htα⟩)]
                  have : Q t ≤ Q α := hQmono ht hα htα
                  exact max_eq_left (by linarith)
                · rw [Set.indicator_of_notMem (fun h => htα h.2)]
                  have : Q α ≤ Q t := hQmono hα ht (le_of_not_ge htα)
                  exact max_eq_right (by linarith)
            rw [hF2 (Q α), heq, hlin]
            ring
          exact ⟨hQint, hK1, hK2⟩
        obtain ⟨hXint, hX1, hX2⟩ := key X hX
        obtain ⟨hYint, hY1, hY2⟩ := key Y hY
        have hcomp : ∀ α ∈ Set.Ioo (0:ℝ) 1,
            DualSSD.MeanRisk.secondQuantileR P Y α ≤ DualSSD.MeanRisk.secondQuantileR P X α := by
          intro α hα
          obtain ⟨q, hq⟩ := hY2 α hα
          rw [hq]
          have h1 := hX1 α hα q
          have h2 := hXY q
          nlinarith
        have hcont : ∀ Z, IntegrableOn (DualSSD.MeanRisk.leftQuantile P Z) (Set.Ioo 0 1) →
            IntervalIntegrable (DualSSD.MeanRisk.secondQuantileR P Z) volume 0 p := by
          intro Z hZ
          have hIcc : IntegrableOn (DualSSD.MeanRisk.leftQuantile P Z) (Set.uIcc 0 1) := by
            rw [Set.uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioo]; exact hZ
          have hc := intervalIntegral.continuousOn_primitive_interval hIcc
          apply ContinuousOn.intervalIntegrable
          apply hc.mono
          rw [Set.uIcc_of_le hp.1.le, Set.uIcc_of_le zero_le_one]
          exact Set.Icc_subset_Icc_right hp.2
        have hSle : ∫ α in (0:ℝ)..p, DualSSD.MeanRisk.secondQuantileR P Y α ≤
            ∫ α in (0:ℝ)..p, DualSSD.MeanRisk.secondQuantileR P X α := by
          apply intervalIntegral.integral_mono_ae_restrict hp.1.le (hcont Y hYint) (hcont X hXint)
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          have h0 := (Set.countable_singleton (0:ℝ)).ae_notMem volume
          have h1 := (Set.countable_singleton (1:ℝ)).ae_notMem volume
          filter_upwards [h0, h1] with α h0 h1 hα
          simp only [Set.mem_singleton_iff] at h0 h1
          apply hcomp
          exact ⟨lt_of_le_of_ne hα.1 (Ne.symm h0), lt_of_le_of_ne (hα.2.trans hp.2) h1⟩
        have hform : ∀ Z, IntervalIntegrable (DualSSD.MeanRisk.secondQuantileR P Z) volume 0 p →
            DualSSD.MeanRisk.mean P Z - DualSSD.MeanRisk.tailGini P Z p =
              2 / p ^ 2 * ∫ α in (0:ℝ)..p, DualSSD.MeanRisk.secondQuantileR P Z α := by
          intro Z hZ
          unfold DualSSD.MeanRisk.tailGini
          rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) hZ,
            intervalIntegral.integral_const_mul, integral_id]
          have hp0 : p ≠ 0 := hp.1.ne'
          field_simp
          ring
        rw [hform Y (hcont Y hYint), hform X (hcont X hXint)]
        exact mul_le_mul_of_nonneg_left hSle (by positivity)
