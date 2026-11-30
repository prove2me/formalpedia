-- Prove2me | solution 1 for OTSensitivity.MaxFun.Supplement.theorem_19
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:13:49.078385+00:00
-- url     : https://prove2.me/submissions/60db9dad-e81b-44ef-858c-aa248fb304ba

import Mathlib
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting
import Definitions.hex_9d.hex_da.Def_OTSensitivity_Info_Setting
import Definitions.hex_7c.hex_40.Def_OTSensitivity_MaxFun_Supplement_Entropic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open OTSensitivity
open OTSensitivity.MaxFun
open OTSensitivity.MaxFun.Supplement

/-- Theorem 19, p. 16: for every input `X`, the entropic index (31)
`ι_ε(Y, X) = ξ^{K_ε}(Y, X) / 𝕄^K[Y]` tends to `1` as `ε → ∞` (47). The index is defined when
`0 < 𝕄^K[Y]` (Definition 13) and `𝕄^K[Y] < ∞`; `ξ^{K_ε}(Y, X)` is computed from any version `κ`
of the conditional distribution of `Y` given `X` (`𝓕 = 𝓑(𝒳)`). -/
theorem solution {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [TopologicalSpace 𝒳] [PolishSpace 𝒳] [m𝒳 : MeasurableSpace 𝒳] [BorelSpace 𝒳]
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : OTSensitivity.MaxFun.IsCost k)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (hX : Measurable X) (hY : Measurable Y)
    (hMK0 : 0 < OTSensitivity.MaxFun.MK k (P.map Y))
    (hMK : OTSensitivity.MaxFun.MK k (P.map Y) < ⊤)
    (κ : Kernel 𝒳 𝒴) (hκ : OTSensitivity.Info.IsCondDistrib P X Y m𝒳 κ) :
    Tendsto (fun ε : ℝ≥0 => xiEps k ε P X Y κ / OTSensitivity.MaxFun.MK k (P.map Y)) atTop
      (𝓝 1) := by
        have hkm : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
        -- core Donsker–Varadhan bound
        have hcore : ∀ (ε : ℝ≥0) (n : ℕ), 1 ≤ ε → (n : ℝ≥0) ≤ ε →
            ∀ (ρ π : Measure (𝒴 × 𝒴)), IsProbabilityMeasure ρ → IsProbabilityMeasure π →
            ∫⁻ w, min (k w.1 w.2) n ∂ρ ≤
              ∫⁻ w, k w.1 w.2 ∂π + (ε : ℝ≥0∞) * InformationTheory.klDiv π ρ
                + ENNReal.ofReal ((n : ℝ) ^ 2 / ε) := by
          intro ε n hε1 hεn ρ π hρ hπ
          have hε0 : (ε : ℝ≥0∞) ≠ 0 := by
            have : (0 : ℝ≥0) < ε := lt_of_lt_of_le one_pos hε1
            exact_mod_cast this.ne'
          by_cases hkl : InformationTheory.klDiv π ρ = ⊤
          · simp [hkl, ENNReal.mul_top hε0]
          obtain ⟨hac, hint⟩ := InformationTheory.klDiv_ne_top_iff.1 hkl
          set g : 𝒴 × 𝒴 → ℝ := fun w => (min (k w.1 w.2) n).toReal with hg_def
          have hg_meas : Measurable g := (hkm.min measurable_const).ennreal_toReal
          have hg0 : ∀ w, 0 ≤ g w := fun w => ENNReal.toReal_nonneg
          have hgn : ∀ w, g w ≤ n := by
            intro w
            apply ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _)
            rw [ENNReal.ofReal_natCast]; exact min_le_right _ _
          have hgint : ∀ (m : Measure (𝒴 × 𝒴)), IsProbabilityMeasure m → Integrable g m := by
            intro m hm
            refine Integrable.of_bound hg_meas.aestronglyMeasurable n (ae_of_all _ fun w => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (hg0 w)]; exact hgn w
          have hlint : ∀ (m : Measure (𝒴 × 𝒴)), IsProbabilityMeasure m →
              ∫⁻ w, min (k w.1 w.2) n ∂m = ENNReal.ofReal (∫ w, g w ∂m) := by
            intro m hm
            rw [ofReal_integral_eq_lintegral_ofReal (hgint m hm) (ae_of_all _ hg0)]
            refine lintegral_congr fun w => ?_
            rw [hg_def]; dsimp only
            rw [ENNReal.ofReal_toReal]
            exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _)
          have hεpos : (0 : ℝ) < ε := by
            have : (1 : ℝ) ≤ ε := by exact_mod_cast hε1
            linarith
          set f : 𝒴 × 𝒴 → ℝ := fun w => -(g w / ε) with hf_def
          have hf_meas : Measurable f := (hg_meas.div_const _).neg
          have hfabs : ∀ w, |f w| ≤ 1 := by
            intro w
            rw [hf_def]; dsimp only
            rw [abs_neg, abs_of_nonneg (div_nonneg (hg0 w) hεpos.le), div_le_one hεpos]
            exact (hgn w).trans (by exact_mod_cast hεn)
          have hexp_int : Integrable (fun w => Real.exp (f w)) ρ := by
            refine Integrable.of_bound (hf_meas.exp).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
            have := div_nonneg (hg0 w) hεpos.le
            simp only [hf_def]; linarith
          have hfπ : Integrable f π := ((hgint π hπ).div_const _).neg
          have h1 := integral_llr_tilted_right hac hfπ hexp_int hint
          have := isProbabilityMeasure_tilted hexp_int
          have hac' : π ≪ ρ.tilted f := hac.trans (absolutelyContinuous_tilted hexp_int)
          have h2 := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac'
            (integrable_llr_tilted_right hac hfπ hint hexp_int)
          simp only [probReal_univ, add_sub_cancel_right] at h2
          have hKL : InformationTheory.klDiv π ρ = ENNReal.ofReal (∫ w, llr π ρ w ∂π) := by
            rw [InformationTheory.klDiv_of_ac_of_integrable hac hint]
            simp
          set L := ∫ w, llr π ρ w ∂π with hL
          set I := ∫ w, Real.exp (f w) ∂ρ with hI
          set a := ∫ w, g w ∂ρ with ha
          set b := ∫ w, g w ∂π with hb
          have hfint : ∫ w, f w ∂π = -(b / ε) := by
            rw [hf_def]; dsimp only
            rw [integral_neg, integral_div]
          have hIpos : 0 < I := integral_exp_pos hexp_int
          have hIle : I ≤ 1 - a / ε + (n : ℝ) ^ 2 / (ε : ℝ) ^ 2 := by
            have hpt : ∀ w, Real.exp (f w) ≤ 1 - g w / ε + (n : ℝ) ^ 2 / (ε : ℝ) ^ 2 := by
              intro w
              have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (hfabs w))).2
              have hsq : f w ^ 2 ≤ (n : ℝ) ^ 2 / (ε : ℝ) ^ 2 := by
                rw [hf_def]; dsimp only
                rw [neg_sq, div_pow]
                gcongr
                exact hgn w
              rw [hf_def] at h hsq ⊢; dsimp only at h hsq ⊢
              linarith
            calc I ≤ ∫ w, (1 - g w / ε + (n : ℝ) ^ 2 / (ε : ℝ) ^ 2) ∂ρ :=
                  integral_mono hexp_int
                    (((integrable_const _).sub ((hgint ρ hρ).div_const _)).add (integrable_const _)) hpt
              _ = 1 - a / ε + (n : ℝ) ^ 2 / (ε : ℝ) ^ 2 := by
                  rw [integral_add (f := fun w => 1 - g w / (ε:ℝ)) ?_ (integrable_const _),
                    integral_sub (integrable_const _) ((hgint ρ hρ).div_const _), integral_div]
                  · simp [ha]
                  · exact (integrable_const _).sub ((hgint ρ hρ).div_const _)
          have hlog : Real.log I ≤ I - 1 := Real.log_le_sub_one_of_pos hIpos
          have hL0 : 0 ≤ L := by
            have := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac hint
            simpa using this
          have hmain : a ≤ b + ε * L + (n : ℝ) ^ 2 / ε := by
            have e1 : 0 ≤ L + b / ε - a / ε + (n : ℝ) ^ 2 / (ε : ℝ) ^ 2 := by
              rw [h1, hfint] at h2; linarith
            have e2 := mul_nonneg hεpos.le e1
            have e3 : (ε : ℝ) * (L + b / ε - a / ε + (n : ℝ) ^ 2 / (ε : ℝ) ^ 2)
                = ε * L + b - a + (n : ℝ) ^ 2 / ε := by
              field_simp
            linarith
          calc ∫⁻ w, min (k w.1 w.2) n ∂ρ = ENNReal.ofReal a := hlint ρ hρ
            _ ≤ ENNReal.ofReal (b + ε * L + (n : ℝ) ^ 2 / ε) := ENNReal.ofReal_le_ofReal hmain
            _ ≤ ENNReal.ofReal b + ENNReal.ofReal (ε * L) + ENNReal.ofReal ((n : ℝ) ^ 2 / ε) := by
                refine (ENNReal.ofReal_add_le).trans ?_
                gcongr
                exact ENNReal.ofReal_add_le
            _ ≤ ∫⁻ w, k w.1 w.2 ∂π + (ε : ℝ≥0∞) * InformationTheory.klDiv π ρ
                + ENNReal.ofReal ((n : ℝ) ^ 2 / ε) := by
                gcongr
                · rw [← hlint π hπ]
                  exact lintegral_mono fun w => min_le_left _ _
                · rw [hKL, ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
        set ν := P.map Y with hν
        set μ := P.map X with hμ
        have hνP : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hY.aemeasurable
        have hμP : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hX.aemeasurable
        have hκM : IsMarkovKernel κ := hκ.1
        have hbind : μ.bind (Kernel.const 𝒳 ν ×ₖ κ) = ν.prod ν := by
          symm
          refine Measure.prod_eq fun s t hs ht => ?_
          rw [Measure.bind_apply (hs.prod ht) (Kernel.measurable _).aemeasurable]
          simp_rw [Kernel.prod_apply, Kernel.const_apply, Measure.prod_prod]
          rw [lintegral_const_mul _ (κ.measurable_coe ht)]
          congr 1
          have := hκ.2.2 Set.univ MeasurableSet.univ t ht
          rw [Set.preimage_univ, Set.univ_inter, Measure.restrict_univ] at this
          rw [hν, Measure.map_apply hY ht, this]
        have hid : ∀ f : 𝒴 × 𝒴 → ℝ≥0∞, Measurable f →
            ∫⁻ x, ∫⁻ w, f w ∂(ν.prod (κ x)) ∂μ = ∫⁻ w, f w ∂(ν.prod ν) := by
          intro f hf
          rw [← hbind, Measure.lintegral_bind (Kernel.measurable _).aemeasurable hf.aemeasurable]
          simp_rw [Kernel.prod_apply, Kernel.const_apply]
        have hup : ∀ ε : ℝ≥0, ∀ x, entropicTransportCost k ε ν (κ x)
            ≤ ∫⁻ w, k w.1 w.2 ∂(ν.prod (κ x)) := by
          intro ε x
          unfold entropicTransportCost
          refine iInf₂_le_of_le (ν.prod (κ x)) ⟨inferInstance, by simp, by simp⟩ ?_
          simp [InformationTheory.klDiv_self]
        have hMKprod : OTSensitivity.MaxFun.MK k ν = ∫⁻ w, k w.1 w.2 ∂(ν.prod ν) := by
          rw [lintegral_prod _ hkm.aemeasurable]; rfl
        have hxi_le : ∀ ε : ℝ≥0, xiEps k ε P X Y κ ≤ OTSensitivity.MaxFun.MK k ν := by
          intro ε
          rw [hMKprod, ← hid _ hkm]
          exact lintegral_mono (hup ε)
        have hlow : ∀ (ε : ℝ≥0) (n : ℕ), 1 ≤ ε → (n : ℝ≥0) ≤ ε →
            ∫⁻ w, min (k w.1 w.2) n ∂(ν.prod ν)
              ≤ xiEps k ε P X Y κ + ENNReal.ofReal ((n : ℝ) ^ 2 / ε) := by
          intro ε n hε1 hεn
          rw [← hid _ (hkm.min measurable_const)]
          calc ∫⁻ x, ∫⁻ w, min (k w.1 w.2) n ∂(ν.prod (κ x)) ∂μ
              ≤ ∫⁻ x, (entropicTransportCost k ε ν (κ x) + ENNReal.ofReal ((n : ℝ) ^ 2 / ε)) ∂μ := by
                refine lintegral_mono fun x => ?_
                rw [← tsub_le_iff_right]
                unfold entropicTransportCost
                refine le_iInf₂ fun π hπ => ?_
                rw [tsub_le_iff_right]
                exact hcore ε n hε1 hεn _ π inferInstance hπ.1
            _ = xiEps k ε P X Y κ + ENNReal.ofReal ((n : ℝ) ^ 2 / ε) := by
                rw [lintegral_add_right _ measurable_const]
                simp [xiEps, hν, hμ]
        have hsup : ⨆ n : ℕ, ∫⁻ w, min (k w.1 w.2) n ∂(ν.prod ν) = OTSensitivity.MaxFun.MK k ν := by
          rw [hMKprod, ← lintegral_iSup (fun n => hkm.min measurable_const)
            (fun m n hmn w => min_le_min_left _ (by exact_mod_cast hmn))]
          congr 1; ext w
          rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
        have hT : Tendsto (fun ε : ℝ≥0 => xiEps k ε P X Y κ) atTop
            (𝓝 (OTSensitivity.MaxFun.MK k ν)) := by
          rw [tendsto_order]; constructor
          · intro a ha
            rw [← hsup, lt_iSup_iff] at ha
            obtain ⟨n, hn⟩ := ha
            set B := ∫⁻ w, min (k w.1 w.2) n ∂(ν.prod ν) with hB
            have hBtop : B ≠ ⊤ := ne_top_of_le_ne_top hMK.ne (hsup ▸ le_iSup (fun n : ℕ =>
              ∫⁻ w, min (k w.1 w.2) n ∂(ν.prod ν)) n)
            have hBa : B - a ≠ ⊤ := ne_top_of_le_ne_top hBtop tsub_le_self
            have hδ : 0 < (B - a).toReal := ENNReal.toReal_pos (tsub_pos_of_lt hn).ne' hBa
            set δ := (B - a).toReal with hδdef
            have hq : (0 : ℝ) ≤ (n : ℝ) ^ 2 / δ := by positivity
            filter_upwards [eventually_ge_atTop (max (max 1 (n : ℝ≥0)) (⟨(n : ℝ) ^ 2 / δ, hq⟩ + 1))]
              with ε hε
            have hε1 : 1 ≤ ε := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hε)
            have hεn : (n : ℝ≥0) ≤ ε := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hε)
            have hεδ : (n : ℝ) ^ 2 / δ + 1 ≤ ε := by
              have := le_trans (le_max_right _ _) hε
              exact_mod_cast this
            have hεpos : (0 : ℝ) < ε := by
              have : (1 : ℝ) ≤ ε := by exact_mod_cast hε1
              linarith
            have hc : ENNReal.ofReal ((n : ℝ) ^ 2 / ε) < B - a := by
              rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hBa, div_lt_iff₀ hεpos]
              have h3 : (n : ℝ) ^ 2 / δ < ε := by linarith
              rw [div_lt_iff₀ hδ] at h3
              linarith [mul_comm δ (ε : ℝ)]
            have h1 : a + ENNReal.ofReal ((n : ℝ) ^ 2 / ε) < B := lt_tsub_iff_left.1 hc
            have h2 := hlow ε n hε1 hεn
            exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 (h1.trans_le h2)
          · intro a ha
            exact Eventually.of_forall fun ε => (hxi_le ε).trans_lt ha
        have := ENNReal.Tendsto.div_const hT (Or.inr hMK0.ne')
        rwa [ENNReal.div_self hMK0.ne' hMK.ne] at this
