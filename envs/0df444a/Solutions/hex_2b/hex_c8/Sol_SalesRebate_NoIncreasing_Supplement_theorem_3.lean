-- Prove2me | solution 1 for SalesRebate.NoIncreasing.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:34:05.834604+00:00
-- url     : https://prove2.me/submissions/d48ca7a5-5e63-4a63-88d0-defd2a6a12c4

import Mathlib
import Definitions.hex_a9.hex_72.Def_BlackScholesModel_Core
import Definitions.hex_65.hex_51.Def_SalesRebate_NoIncreasing_Setting
import Definitions.hex_26.hex_ae.Def_SalesRebate_NoIncreasing_Supplement_Problems

open SalesRebate
open SalesRebate.NoIncreasing
open SalesRebate.NoIncreasing.Supplement

open MeasureTheory ProbabilityTheory BlackScholesModel Filter Topology
set_option maxHeartbeats 0

theorem solution (M : Model) (hM : M.Valid) (p : ℝ) (hp : M.IsMarketPrice p) :
    (∃ rhat c, IsOptimalSC M p rhat c) ∧
      ∀ rhat c, IsOptimalSC M p rhat c → ∃ vc : ℝ,
        (rhat =ᵐ[volume] fun v => if v ≤ vc then rM M p else 0) ∧
        p = c + rM M p * stdNormalCDF ((vc - M.postMean c) / sigmaV M) ∧
        stdNormalCDF ((vc - c) / M.σε) / (stdNormalPDF ((vc - c) / M.σε) / M.σε) =
          c / (1 - M.tau * rM M p * (stdNormalPDF ((vc - M.postMean c) / sigmaV M) / sigmaV M)) := by
            (
            have hθ := hM.σθ_pos
            have hε := hM.σε_pos
            have hgI : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
              have := integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
              refine this.congr (Eventually.of_forall fun z => ?_)
              simp only; congr 1; ring
            have hPDFle : ∀ x, stdNormalPDF x ≤ 1 := by
              intro x; unfold stdNormalPDF
              have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith)
              have h2 : 1 ≤ Real.sqrt (2 * Real.pi) := by
                rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
              have h3 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
              have := mul_le_mul h3 h1 (Real.exp_pos _).le zero_le_one
              linarith
            have hΦe : stdNormalCDF = fun x => (1 / Real.sqrt (2 * Real.pi)) *
                ((∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2)) + ∫ z in (0:ℝ)..x, Real.exp (-z ^ 2 / 2)) := by
              funext x
              unfold stdNormalCDF
              rw [← intervalIntegral.integral_Iic_sub_Iic hgI.integrableOn hgI.integrableOn]
              ring
            have hCDFpos : ∀ x : ℝ, 0 < stdNormalCDF x := by
              intro x
              unfold stdNormalCDF
              apply mul_pos
              · positivity
              · have hint := hgI
                rw [integral_pos_iff_support_of_nonneg (fun z => (Real.exp_pos _).le) hint.integrableOn]
                have : Function.support (fun z : ℝ => Real.exp (-z ^ 2 / 2)) = Set.univ := by
                  ext z; simp [(Real.exp_pos _).ne']
                rw [this, Measure.restrict_apply_univ]
                simp [Real.volume_Iic]
            have hσ : 0 < M.σ := by unfold Model.σ; positivity
            have hp0 : 0 < p := by
              have h1 := hp 1 zero_le_one
              have h2 := hCDFpos ((M.θ - 1) / M.σ)
              have h3 := hCDFpos ((M.θ - p) / M.σ)
              by_contra h
              push Not at h
              have h4 : p * stdNormalCDF ((M.θ - p) / M.σ) ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨h, h3.le⟩)
              linarith only [h1, h2, h4]
            have hB : 0 < spreadBound M := by unfold spreadBound; positivity
            have hrM : 0 < rM M p := lt_min hp0 hB
            have hσv : 0 < sigmaV M := by unfold sigmaV Model.σv2; positivity
            have hstd : ∀ t : ℝ, ((gaussianReal 0 1) (Set.Iic t)).toReal = stdNormalCDF t := by
              intro t
              have h1 : ((gaussianReal 0 1) (Set.Iic t)).toReal
                  = ∫ x, (Set.Iic t).indicator (fun _ => (1:ℝ)) x ∂(gaussianReal 0 1) := by
                rw [integral_indicator_const _ measurableSet_Iic]
                simp [measureReal_def]
              rw [h1, integral_gaussianReal_eq_integral_smul one_ne_zero]
              have h2 : (fun x => gaussianPDFReal 0 1 x • (Set.Iic t).indicator (fun _ => (1:ℝ)) x)
                  = (Set.Iic t).indicator (fun x => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-x ^ 2 / 2)) := by
                funext x
                by_cases hx : x ∈ Set.Iic t
                · simp [Set.indicator_of_mem hx, gaussianPDFReal_def]
                · simp [Set.indicator_of_notMem hx]
              rw [h2, integral_indicator measurableSet_Iic, integral_const_mul]
              rfl
            have hgauss : ∀ (μ s : ℝ), 0 < s → ∀ t, ((gaussianReal μ (s^2).toNNReal) (Set.Iic t)).toReal
                = stdNormalCDF ((t - μ) / s) := by
              intro μ s hs t
              have hmap : gaussianReal μ (s^2).toNNReal
                  = Measure.map (fun z => s * z + μ) (gaussianReal 0 1) := by
                have h1 := gaussianReal_map_const_mul (μ := 0) (v := 1) s
                have h2 := gaussianReal_map_add_const (μ := s * 0) (v := NNReal.mk (s ^ 2) (sq_nonneg s) * 1) μ
                have h3 : Measure.map (fun z => s * z + μ) (gaussianReal 0 1)
                    = Measure.map (fun x => x + μ) (Measure.map (fun x => s * x) (gaussianReal 0 1)) := by
                  rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
                rw [h3, h1, h2]
                congr 1
                · ring
                · ext; simp [Real.toNNReal_of_nonneg (sq_nonneg s)]
              rw [hmap, Measure.map_apply (by fun_prop) measurableSet_Iic, ← hstd]
              congr 2
              ext z
              simp only [Set.mem_preimage, Set.mem_Iic]
              rw [le_div_iff₀ hs]
              constructor <;> intro h <;> linarith
            have hσv2 : M.σv2 = sigmaV M ^ 2 := by
              unfold sigmaV; rw [Real.sq_sqrt]; unfold Model.σv2; positivity
            have hcondBB : ∀ (r vc x : ℝ), M.condReward (fun v => if v ≤ vc then r else 0) x
                = r * stdNormalCDF ((vc - M.postMean x) / sigmaV M) := by
              intro r vc x
              unfold Model.condReward Model.posterior
              have : (fun v : ℝ => if v ≤ vc then r else 0) = (Set.Iic vc).indicator (fun _ => r) := by
                funext v; by_cases hv : v ≤ vc <;> simp [Set.indicator, hv]
              rw [this, integral_indicator_const _ measurableSet_Iic, hσv2, measureReal_def,
                hgauss _ _ hσv, smul_eq_mul, mul_comm]
            have hσv2ne : M.σv2.toNNReal ≠ 0 := by
              have : 0 < M.σv2 := by rw [hσv2]; positivity
              exact (Real.toNNReal_pos.mpr this).ne'
            have hint1 : ∀ u : ℝ, Integrable (fun s : ℝ => Real.exp (u * s - s ^ 2 / 2)) := by
              intro u
              have h0 := (integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).comp_sub_right u
              have h1 := h0.const_mul (Real.exp (u ^ 2 / 2))
              refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
              simp only
              rw [← Real.exp_add]; congr 1; ring
            have hmills : ∀ u, stdNormalCDF u / stdNormalPDF u = ∫ s in Set.Ici (0:ℝ), Real.exp (u * s - s ^ 2 / 2) := by
              intro u
              have hI : ∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)
                  = Real.exp (-u ^ 2 / 2) * ∫ s in Set.Ici (0:ℝ), Real.exp (u * s - s ^ 2 / 2) := by
                rw [← integral_indicator measurableSet_Iic,
                  ← integral_sub_left_eq_self _ volume u, ← integral_const_mul,
                  ← integral_indicator measurableSet_Ici]
                congr 1; funext s
                by_cases hs : (0:ℝ) ≤ s
                · rw [Set.indicator_of_mem (show u - s ∈ Set.Iic u by simp [hs]),
                    Set.indicator_of_mem (show s ∈ Set.Ici (0:ℝ) from hs), ← Real.exp_add]
                  congr 1; ring
                · rw [Set.indicator_of_notMem (show u - s ∉ Set.Iic u by simp; linarith),
                    Set.indicator_of_notMem (show s ∉ Set.Ici (0:ℝ) by simpa using hs)]
              unfold stdNormalCDF stdNormalPDF
              rw [hI]
              have : 0 < 1 / Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / 2) := by positivity
              field_simp
            have hmono : StrictMono (fun u => stdNormalCDF u / stdNormalPDF u) := by
              intro u u' huu
              simp only [hmills]
              rw [← sub_pos, ← integral_sub (hint1 u').integrableOn (hint1 u).integrableOn]
              have hnn : ∀ s ∈ Set.Ici (0:ℝ), 0 ≤ Real.exp (u' * s - s ^ 2 / 2) - Real.exp (u * s - s ^ 2 / 2) := by
                intro s hs
                simp only [Set.mem_Ici] at hs
                rw [sub_nonneg]; apply Real.exp_le_exp.mpr; linarith only [mul_le_mul_of_nonneg_right huu.le hs]
              rw [setIntegral_pos_iff_support_of_nonneg_ae]
              · have hsub : Set.Ioi (0:ℝ) ⊆ Function.support (fun s => Real.exp (u' * s - s ^ 2 / 2) - Real.exp (u * s - s ^ 2 / 2)) ∩ Set.Ici 0 := by
                  intro s hs
                  simp only [Set.mem_Ioi] at hs
                  refine ⟨?_, le_of_lt hs⟩
                  simp only [Function.mem_support]
                  apply ne_of_gt; rw [sub_pos]; apply Real.exp_lt_exp.mpr; linarith only [mul_lt_mul_of_pos_right huu hs]
                refine lt_of_lt_of_le ?_ (measure_mono hsub)
                simp
              · exact (ae_restrict_iff' measurableSet_Ici).mpr (Filter.Eventually.of_forall hnn)
              · exact ((hint1 u').sub (hint1 u)).integrableOn
            have hbayes : ∀ c v : ℝ, gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v * (stdNormalPDF ((c - v) / M.σε) / M.σε)
                = M.psi c * gaussianPDFReal (M.postMean c) M.σv2.toNNReal v := by
              intro c v
              have hS : 0 < M.σε ^ 2 + M.σθ ^ 2 := by positivity
              have hv2 : 0 ≤ M.σv2 := by unfold Model.σv2; positivity
              simp only [gaussianPDFReal_def, Real.coe_toNNReal _ (sq_nonneg _), Real.coe_toNNReal _ hv2]
              unfold Model.psi stdNormalPDF Model.postMean Model.tau Model.σ
              unfold Model.σv2
              have hsq : Real.sqrt (M.σε ^ 2 + M.σθ ^ 2) ^ 2 = M.σε ^ 2 + M.σθ ^ 2 := Real.sq_sqrt hS.le
              have hsθ : Real.sqrt (2 * Real.pi * M.σθ ^ 2) = Real.sqrt (2 * Real.pi) * M.σθ := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hθ.le]
              have hsv : Real.sqrt (2 * Real.pi * (M.σε ^ 2 * M.σθ ^ 2 / (M.σε ^ 2 + M.σθ ^ 2)))
                  = Real.sqrt (2 * Real.pi) * (M.σε * M.σθ / Real.sqrt (M.σε ^ 2 + M.σθ ^ 2)) := by
                rw [Real.sqrt_mul (by positivity)]
                congr 1
                rw [Real.sqrt_div' _ hS.le, Real.sqrt_mul (by positivity), Real.sqrt_sq hε.le, Real.sqrt_sq hθ.le]
              rw [hsθ, hsv]
              have hsS : 0 < Real.sqrt (M.σε ^ 2 + M.σθ ^ 2) := Real.sqrt_pos.mpr hS
              have hpi : 0 < Real.sqrt (2 * Real.pi) := by positivity
              have e1 : ∀ a b : ℝ, Real.exp a * Real.exp b = Real.exp (a + b) := fun a b => (Real.exp_add a b).symm
              have hexp : -(v - M.θ) ^ 2 / (2 * M.σθ ^ 2) + -((c - v) / M.σε) ^ 2 / 2
                  = -((M.θ - c) / Real.sqrt (M.σε ^ 2 + M.σθ ^ 2)) ^ 2 / 2 +
                    -(v - (M.σθ ^ 2 / (M.σε ^ 2 + M.σθ ^ 2) * c + (1 - M.σθ ^ 2 / (M.σε ^ 2 + M.σθ ^ 2)) * M.θ)) ^ 2 /
                      (2 * (M.σε ^ 2 * M.σθ ^ 2 / (M.σε ^ 2 + M.σθ ^ 2))) := by
                rw [div_pow (M.θ - c), hsq]
                field_simp
                ring
              calc _ = (Real.sqrt (2 * Real.pi) * M.σθ)⁻¹ * (1 / Real.sqrt (2 * Real.pi)) / M.σε *
                    Real.exp (-(v - M.θ) ^ 2 / (2 * M.σθ ^ 2) + -((c - v) / M.σε) ^ 2 / 2) := by
                      rw [← e1]; ring
                _ = _ := by
                  rw [hexp, ← e1]
                  field_simp
            have hθ2ne : (M.σθ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
            have hφsymm : ∀ c v : ℝ, stdNormalPDF ((c - v) / M.σε) = stdNormalPDF ((v - c) / M.σε) := by
              intro c v; unfold stdNormalPDF; congr 2; rw [← neg_sub v c, neg_div]; ring
            have hbayesI : ∀ (c : ℝ) (f : ℝ → ℝ), ∫ v, f v * (stdNormalPDF ((v - c) / M.σε) / M.σε) ∂M.prior
                = M.psi c * ∫ v, f v ∂M.posterior c := by
              intro c f
              unfold Model.prior Model.posterior
              rw [integral_gaussianReal_eq_integral_smul hθ2ne, integral_gaussianReal_eq_integral_smul hσv2ne,
                ← integral_const_mul]
              congr 1; funext v
              simp only [smul_eq_mul]
              have := hbayes c v
              rw [hφsymm] at this
              linear_combination f v * this
            have hvolac : (volume : Measure ℝ) ≪ M.prior := by
              intro s hs
              unfold Model.prior at hs
              rw [gaussianReal_of_var_ne_zero _ hθ2ne, withDensity_apply_eq_zero' (by fun_prop)] at hs
              have : {x | gaussianPDF M.θ (M.σθ ^ 2).toNNReal x ≠ 0} = Set.univ := by
                ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                unfold gaussianPDF
                simp [gaussianPDFReal_pos _ _ _ hθ2ne]
              rwa [this, Set.univ_inter] at hs
            have hcdfeq : ∀ x, stdNormalCDF x = cdf (gaussianReal 0 1) x := by
              intro x; rw [cdf_eq_real, measureReal_def, hstd]
            have hCDFmeas : Measurable stdNormalCDF := by
              have : stdNormalCDF = fun x => cdf (gaussianReal 0 1) x := funext hcdfeq
              rw [this]; exact (cdf (gaussianReal 0 1)).mono.measurable
            have hCDFle : ∀ x, stdNormalCDF x ≤ 1 := by
              intro x; rw [hcdfeq]; exact cdf_le_one _ _
            have hPDFpos : ∀ x, 0 < stdNormalPDF x := by intro x; unfold stdNormalPDF; positivity
            have hprob : IsProbabilityMeasure M.prior := by unfold Model.prior; infer_instance
            have hdiff : ∀ c vc v : ℝ, stdNormalCDF ((v - c) / M.σε)
                - (stdNormalCDF ((vc - c) / M.σε) / (stdNormalPDF ((vc - c) / M.σε) / M.σε))
                  * (stdNormalPDF ((v - c) / M.σε) / M.σε)
                = stdNormalPDF ((v - c) / M.σε) *
                  (stdNormalCDF ((v - c) / M.σε) / stdNormalPDF ((v - c) / M.σε)
                    - stdNormalCDF ((vc - c) / M.σε) / stdNormalPDF ((vc - c) / M.σε)) := by
              intro c vc v
              have h1 := hPDFpos ((v - c) / M.σε)
              have h2 := hPDFpos ((vc - c) / M.σε)
              field_simp
            have hNP : ∀ (c vc : ℝ) (r : ℝ → ℝ), Measurable r → (∀ v, r v ∈ Set.Icc 0 (rM M p)) →
                ∫ v, r v ∂M.posterior c = ∫ v, (if v ≤ vc then rM M p else 0) ∂M.posterior c →
                (∫ v, (if v ≤ vc then rM M p else 0) * stdNormalCDF ((v - c) / M.σε) ∂M.prior
                    ≤ ∫ v, r v * stdNormalCDF ((v - c) / M.σε) ∂M.prior) ∧
                (∫ v, (if v ≤ vc then rM M p else 0) * stdNormalCDF ((v - c) / M.σε) ∂M.prior
                    = ∫ v, r v * stdNormalCDF ((v - c) / M.σε) ∂M.prior →
                  r =ᵐ[volume] fun v => if v ≤ vc then rM M p else 0) := by
              intro c vc r hr hrb hcon
              set t : ℝ → ℝ := fun v => if v ≤ vc then rM M p else 0 with ht
              set k : ℝ → ℝ := fun v => stdNormalCDF ((v - c) / M.σε) with hk
              set h : ℝ → ℝ := fun v => stdNormalPDF ((v - c) / M.σε) / M.σε with hh
              set R : ℝ → ℝ := fun u => stdNormalCDF u / stdNormalPDF u with hR
              set lam : ℝ := k vc / h vc with hlam
              have htm : Measurable t := by
                rw [ht]; exact Measurable.ite measurableSet_Iic measurable_const measurable_const
              have hkm : Measurable k := hCDFmeas.comp (by fun_prop)
              have hPDFmeas : Measurable stdNormalPDF := by unfold stdNormalPDF; fun_prop
              have hhm : Measurable h := (hPDFmeas.comp (by fun_prop)).div_const _
              have hkb : ∀ v, |k v| ≤ 1 := fun v => abs_le.mpr ⟨by linarith [hCDFpos ((v - c) / M.σε)], hCDFle _⟩
              have hhb : ∀ v, |h v| ≤ 1 / M.σε := by
                intro v; rw [hh, abs_div, abs_of_pos hε, abs_of_pos (hPDFpos _)]
                exact div_le_div_of_nonneg_right (hPDFle _) hε.le
              have hrb' : ∀ v, |r v| ≤ rM M p := fun v => abs_le.mpr ⟨by linarith [(hrb v).1, hrM], (hrb v).2⟩
              have htb : ∀ v, |t v| ≤ rM M p := by
                intro v; rw [ht]; dsimp only; split_ifs <;> simp [abs_of_pos hrM, hrM.le]
              have hint : ∀ f g : ℝ → ℝ, Measurable f → Measurable g → ∀ A B : ℝ, (∀ v, |f v| ≤ A) → (∀ v, |g v| ≤ B) →
                  Integrable (fun v => f v * g v) M.prior := by
                intro f g hf hg A B hA hB'
                refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable (A * B) (Eventually.of_forall fun v => ?_)
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (hA v) (hB' v) (abs_nonneg _) ((abs_nonneg _).trans (hA v))
              have hsgn : ∀ v, k v - lam * h v = stdNormalPDF ((v - c) / M.σε) * (R ((v - c) / M.σε) - R ((vc - c) / M.σε)) := by
                intro v; exact hdiff c vc v
              have hg0 : ∀ v, 0 ≤ (r v - t v) * (k v - lam * h v) := by
                intro v
                rw [hsgn]
                have hp' := hPDFpos ((v - c) / M.σε)
                rcases le_or_gt v vc with hv | hv
                · have hRle : R ((v - c) / M.σε) ≤ R ((vc - c) / M.σε) :=
                    hmono.monotone (div_le_div_of_nonneg_right (by linarith) hε.le)
                  have : t v = rM M p := by rw [ht]; simp [hv]
                  rw [this]
                  apply mul_nonneg_of_nonpos_of_nonpos
                  · linarith [(hrb v).2]
                  · exact mul_nonpos_iff.mpr (Or.inl ⟨hp'.le, by linarith only [hRle]⟩)
                · have hRle : R ((vc - c) / M.σε) < R ((v - c) / M.σε) :=
                    hmono (div_lt_div_of_pos_right (by linarith) hε)
                  have : t v = 0 := by rw [ht]; simp [not_le.mpr hv]
                  rw [this]
                  apply mul_nonneg
                  · linarith [(hrb v).1]
                  · exact mul_nonneg hp'.le (by linarith only [hRle])
              have hgint : Integrable (fun v => (r v - t v) * (k v - lam * h v)) M.prior := by
                have e : (fun v => (r v - t v) * (k v - lam * h v))
                    = fun v => (r v * k v - t v * k v) - lam * (r v * h v - t v * h v) := by funext v; ring
                rw [e]
                exact ((hint r k hr hkm _ _ hrb' hkb).sub (hint t k htm hkm _ _ htb hkb)).sub
                  (((hint r h hr hhm _ _ hrb' hhb).sub (hint t h htm hhm _ _ htb hhb)).const_mul lam)
              have hgeq : ∫ v, (r v - t v) * (k v - lam * h v) ∂M.prior
                  = ∫ v, r v * k v ∂M.prior - ∫ v, t v * k v ∂M.prior := by
                have e : (fun v => (r v - t v) * (k v - lam * h v))
                    = fun v => (r v * k v - t v * k v) - lam * (r v * h v - t v * h v) := by funext v; ring
                rw [e, integral_sub, integral_sub, integral_const_mul, integral_sub, hh, hbayesI, hbayesI, hcon]
                · ring
                all_goals first
                  | exact hint r k hr hkm _ _ hrb' hkb
                  | exact hint t k htm hkm _ _ htb hkb
                  | exact hint r h hr hhm _ _ hrb' hhb
                  | exact hint t h htm hhm _ _ htb hhb
                  | exact (hint r k hr hkm _ _ hrb' hkb).sub (hint t k htm hkm _ _ htb hkb)
                  | exact (((hint r h hr hhm _ _ hrb' hhb).sub (hint t h htm hhm _ _ htb hhb)).const_mul lam)
              have hgnn : 0 ≤ ∫ v, (r v - t v) * (k v - lam * h v) ∂M.prior := integral_nonneg hg0
              refine ⟨by linarith, fun heq => ?_⟩
              have hz : ∫ v, (r v - t v) * (k v - lam * h v) ∂M.prior = 0 := by linarith
              rw [integral_eq_zero_iff_of_nonneg hg0 hgint] at hz
              have hz' := hvolac.ae_le hz
              have hsing : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ vc := by
                rw [ae_iff]; simp
              filter_upwards [hz', hsing] with v hv hne
              simp only [Pi.zero_apply] at hv
              rcases mul_eq_zero.mp hv with h1 | h1
              · linarith
              · exfalso
                rw [hsgn] at h1
                have hp' := hPDFpos ((v - c) / M.σε)
                rcases lt_or_gt_of_ne hne with hv' | hv'
                · have := hmono (div_lt_div_of_pos_right (show v - c < vc - c by linarith) hε)
                  simp only [hR] at this h1
                  rcases mul_eq_zero.mp h1 with h2 | h2 <;> [linarith; linarith]
                · have := hmono (div_lt_div_of_pos_right (show vc - c < v - c by linarith) hε)
                  simp only [hR] at this h1
                  rcases mul_eq_zero.mp h1 with h2 | h2 <;> [linarith; linarith]
            have hCDFcont : Continuous stdNormalCDF := by
              have hg := hgI
              have e := hΦe
              rw [e]
              exact continuous_const.mul (continuous_const.add
                (intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable) 0))
            have hCDFsurj : ∀ y : ℝ, 0 < y → y < 1 → ∃ z, stdNormalCDF z = y := by
              intro y hy0 hy1
              have hT := tendsto_cdf_atTop (gaussianReal 0 1)
              have hBt := tendsto_cdf_atBot (gaussianReal 0 1)
              obtain ⟨b, hb⟩ := (hT.eventually (lt_mem_nhds hy1)).exists
              obtain ⟨a, ha⟩ := (hBt.eventually (gt_mem_nhds hy0)).exists
              rw [← hcdfeq] at ha hb
              obtain ⟨z, hz⟩ := intermediate_value_univ a b hCDFcont ⟨ha.le, hb.le⟩
              exact ⟨z, hz⟩
            have hintB : ∀ f : ℝ → ℝ, Measurable f → ∀ A : ℝ, (∀ v, |f v| ≤ A) → Integrable f M.prior := by
              intro f hf A hA
              exact Integrable.of_bound hf.aestronglyMeasurable A (Eventually.of_forall fun v => by
                rw [Real.norm_eq_abs]; exact hA v)
            have hprofit : ∀ (r : ℝ → ℝ) (c : ℝ), Measurable r → (∀ v, r v ∈ Set.Icc 0 p) →
                M.expectedProfit p r c = p * ∫ v, stdNormalCDF ((v - c) / M.σε) ∂M.prior
                  - ∫ v, r v * stdNormalCDF ((v - c) / M.σε) ∂M.prior := by
              intro r c hr hrb
              have hkm : Measurable (fun v : ℝ => stdNormalCDF ((v - c) / M.σε)) := hCDFmeas.comp (by fun_prop)
              have hkb : ∀ v : ℝ, |stdNormalCDF ((v - c) / M.σε)| ≤ 1 :=
                fun v => abs_le.mpr ⟨by linarith [hCDFpos ((v - c) / M.σε)], hCDFle _⟩
              have h1 : Integrable (fun v => p * stdNormalCDF ((v - c) / M.σε)) M.prior :=
                (hintB _ hkm 1 hkb).const_mul p
              have h2 : Integrable (fun v => r v * stdNormalCDF ((v - c) / M.σε)) M.prior := by
                refine hintB _ (hr.mul hkm) (p * 1) (fun v => ?_)
                rw [abs_mul]
                exact mul_le_mul (abs_le.mpr ⟨by linarith [(hrb v).1], (hrb v).2⟩) (hkb v) (abs_nonneg _) hp0.le
              unfold Model.expectedProfit Model.salesVolume
              rw [← integral_const_mul, ← integral_sub h1 h2]
              congr 1; funext v; ring
            have hthrFeas : ∀ c vc : ℝ, p = c + rM M p * stdNormalCDF ((vc - M.postMean c) / sigmaV M) →
                FeasibleSC M p (fun v => if v ≤ vc then rM M p else 0) c := by
              intro c vc hc
              refine ⟨⟨Measurable.ite measurableSet_Iic measurable_const measurable_const, fun v => ?_⟩, fun v w => ?_, ?_⟩
              · have : rM M p ≤ p := min_le_left _ _
                dsimp only
                split_ifs
                · exact ⟨hrM.le, this⟩
                · exact ⟨le_refl 0, hp0.le⟩
              · have : rM M p ≤ spreadBound M := min_le_right _ _
                have h0 : 0 ≤ rM M p := hrM.le
                dsimp only
                split_ifs <;> linarith
              · rw [hcondBB]; linarith
            have hstruct : ∀ rhat c, IsOptimalSC M p rhat c → (∀ v, rhat v ≤ rM M p) → c < p → p - rM M p < c →
                ∃ vc, (rhat =ᵐ[volume] fun v => if v ≤ vc then rM M p else 0) ∧
                  p = c + rM M p * stdNormalCDF ((vc - M.postMean c) / sigmaV M) := by
              intro rhat c hopt hle hcp hcl
              obtain ⟨z, hz⟩ := hCDFsurj ((p - c) / rM M p) (div_pos (by linarith) hrM)
                (by rw [div_lt_one hrM]; linarith)
              set vc := M.postMean c + sigmaV M * z with hvc
              have hzv : (vc - M.postMean c) / sigmaV M = z := by
                rw [hvc]; field_simp; ring
              have hpc : p = c + rM M p * stdNormalCDF ((vc - M.postMean c) / sigmaV M) := by
                rw [hzv, hz]; field_simp; ring
              refine ⟨vc, ?_, hpc⟩
              have hfe := hthrFeas c vc hpc
              have hle2 := hopt.2 _ _ hfe
              have hmeas := hopt.1.1.1
              have hrb : ∀ v, rhat v ∈ Set.Icc 0 (rM M p) := fun v => ⟨(hopt.1.1.2 v).1, hle v⟩
              have hcon : ∫ v, rhat v ∂M.posterior c = ∫ v, (if v ≤ vc then rM M p else 0) ∂M.posterior c := by
                have h1 := hopt.1.2.2
                have h2 := hfe.2.2
                unfold Model.condReward at h1 h2
                linarith
              obtain ⟨hNP1, hNP2⟩ := hNP c vc rhat hmeas hrb hcon
              apply hNP2
              rw [hprofit _ _ hmeas hopt.1.1.2, hprofit _ _ hfe.1.1 hfe.1.2] at hle2
              linarith
            have hconv : ∀ c : ℝ, ∫ v, stdNormalCDF ((v - c) / M.σε) ∂M.prior = stdNormalCDF ((M.θ - c) / M.σ) := by
              intro c
              set ε : Measure ℝ := gaussianReal 0 (M.σε ^ 2).toNNReal with hεd
              set ν : Measure ℝ := gaussianReal (-M.θ) (M.σθ ^ 2).toNNReal with hνd
              have hν : ν = Measure.map (fun x => -x) M.prior := by
                rw [hνd, Model.prior, gaussianReal_map_neg]
              have hsum : (M.σε ^ 2).toNNReal + (M.σθ ^ 2).toNNReal = (M.σ ^ 2).toNNReal := by
                unfold Model.σ
                rw [Real.sq_sqrt (by positivity), Real.toNNReal_add (by positivity) (by positivity)]
              have hS : MeasurableSet {x : ℝ × ℝ | x.1 + x.2 ≤ -c} := measurableSet_le (by fun_prop) (by fun_prop)
              have h1 : (ε ∗ ν) (Set.Iic (-c)) = (ε.prod ν) {x : ℝ × ℝ | x.1 + x.2 ≤ -c} := by
                unfold Measure.conv
                rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
                rfl
              have h2 : (ε.prod ν) {x : ℝ × ℝ | x.1 + x.2 ≤ -c}
                  = ∫⁻ v, ENNReal.ofReal (stdNormalCDF ((v - c) / M.σε)) ∂M.prior := by
                rw [Measure.prod_apply_symm hS, hν, lintegral_map _ (by fun_prop)]
                · congr 1; funext v
                  have : (fun x : ℝ => (x, -v)) ⁻¹' {x : ℝ × ℝ | x.1 + x.2 ≤ -c} = Set.Iic (v - c) := by
                    ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Iic]; constructor <;> intro h <;> linarith
                  rw [this, ← ENNReal.ofReal_toReal (measure_ne_top ε _), hεd, hgauss 0 M.σε hε]
                  congr 2; ring
                · exact (measurable_measure_prodMk_right hS)
              have h3 : (ε ∗ ν) (Set.Iic (-c)) = ENNReal.ofReal (stdNormalCDF ((M.θ - c) / M.σ)) := by
                rw [hεd, hνd, gaussianReal_conv_gaussianReal, hsum, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
                  hgauss _ _ hσ]
                congr 2; ring
              have hkm : Measurable (fun v : ℝ => stdNormalCDF ((v - c) / M.σε)) := hCDFmeas.comp (by fun_prop)
              have hkb : ∀ v : ℝ, |stdNormalCDF ((v - c) / M.σε)| ≤ 1 :=
                fun v => abs_le.mpr ⟨by linarith [hCDFpos ((v - c) / M.σε)], hCDFle _⟩
              have h4 := ofReal_integral_eq_lintegral_ofReal (hintB _ hkm 1 hkb)
                (Eventually.of_forall fun v => (hCDFpos ((v - c) / M.σε)).le)
              rw [← h2, ← h1, h3] at h4
              have := congrArg ENNReal.toReal h4
              rw [ENNReal.toReal_ofReal (integral_nonneg fun v => (hCDFpos _).le),
                ENNReal.toReal_ofReal (hCDFpos _).le] at this
              exact this
            have hpostac : ∀ c : ℝ, (volume : Measure ℝ) ≪ M.posterior c := by
              intro c s hs
              unfold Model.posterior at hs
              rw [gaussianReal_of_var_ne_zero _ hσv2ne, withDensity_apply_eq_zero' (by fun_prop)] at hs
              have : {x | gaussianPDF (M.postMean c) M.σv2.toNNReal x ≠ 0} = Set.univ := by
                ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                unfold gaussianPDF
                simp [gaussianPDFReal_pos _ _ _ hσv2ne]
              rwa [this, Set.univ_inter] at hs
            have hpriorac : M.prior ≪ (volume : Measure ℝ) := by
              unfold Model.prior; exact gaussianReal_absolutelyContinuous _ hθ2ne
            have hpostprob : ∀ c : ℝ, IsProbabilityMeasure (M.posterior c) := by
              intro c; unfold Model.posterior; infer_instance
            -- a.e. constant rewards (w.r.t. the posterior) have profit `(p - a) Φ((θ - c)/σ)`
            have hconstProfit : ∀ (r : ℝ → ℝ) (c a : ℝ), Measurable r → (∀ v, r v ∈ Set.Icc 0 p) →
                (r =ᵐ[M.posterior c] fun _ => a) → M.expectedProfit p r c = (p - a) * stdNormalCDF ((M.θ - c) / M.σ) := by
              intro r c a hr hrb hae
              rw [hprofit r c hr hrb, ← hconv c]
              have hae' : r =ᵐ[M.prior] fun _ => a := hpriorac.ae_le ((hpostac c).ae_le hae)
              have : ∫ v, r v * stdNormalCDF ((v - c) / M.σε) ∂M.prior
                  = ∫ v, a * stdNormalCDF ((v - c) / M.σε) ∂M.prior := by
                apply integral_congr_ae
                filter_upwards [hae'] with v hv
                rw [hv]
              rw [this, integral_const_mul]; ring
            have hRbound : ∀ u : ℝ, u < 0 → stdNormalCDF u / stdNormalPDF u ≤ -1 / u := by
              intro u hu
              rw [hmills, integral_Ici_eq_integral_Ioi]
              have h1 := integral_exp_mul_Ioi hu 0
              simp only [mul_zero, Real.exp_zero] at h1
              rw [neg_div] at h1 ⊢
              rw [← h1]
              apply setIntegral_mono_on (hint1 u).integrableOn (integrableOn_exp_mul_Ioi hu 0) measurableSet_Ioi
              intro s hs
              apply Real.exp_le_exp.mpr
              linarith only [sq_nonneg s]
            have hΦdiff : ∀ a b Y : ℝ, a ≤ b → |a| ≤ Y → |b| ≤ Y →
                (b - a) * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-Y ^ 2 / 2)) ≤ stdNormalCDF b - stdNormalCDF a := by
              intro a b Y hab ha hb
              have hg := hgI
              unfold stdNormalCDF
              rw [← mul_sub, intervalIntegral.integral_Iic_sub_Iic hg.integrableOn hg.integrableOn]
              rw [mul_comm (b - a), mul_assoc]
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := Real.exp (-Y ^ 2 / 2)))
                hg.intervalIntegrable (fun z hz => by
                  apply Real.exp_le_exp.mpr
                  have : z ^ 2 ≤ Y ^ 2 := by
                    rcases hz with ⟨h1, h2⟩
                    rw [abs_le] at ha hb
                    nlinarith [mul_nonneg (show (0:ℝ) ≤ Y - z by linarith) (show (0:ℝ) ≤ Y + z by linarith)]
                  linarith)
              simp only [intervalIntegral.integral_const, smul_eq_mul] at this
              linarith
            -- key claim: some feasible rebate is strictly more profitable than no rebate at all
            obtain ⟨cZ, hcZ⟩ : ∃ cZ : ℝ → ℝ, cZ = fun z => p - rM M p * stdNormalCDF z := ⟨_, rfl⟩
            obtain ⟨vZ, hvZ⟩ : ∃ vZ : ℝ → ℝ, vZ = fun z => M.postMean (cZ z) + sigmaV M * z := ⟨_, rfl⟩
            obtain ⟨FZ, hFZ⟩ : ∃ FZ : ℝ → ℝ, FZ = fun z =>
                M.expectedProfit p (fun v => if v ≤ vZ z then rM M p else 0) (cZ z) := ⟨_, rfl⟩
            have hfeZ' : ∀ z, FeasibleSC M p (fun v => if v ≤ vZ z then rM M p else 0) (cZ z) := by
              intro z; apply hthrFeas
              have e : (vZ z - M.postMean (cZ z)) / sigmaV M = z := by
                rw [hvZ]; dsimp only; field_simp; ring
              rw [e, hcZ]; ring
            have hkey : ∃ z : ℝ, p * stdNormalCDF ((M.θ - p) / M.σ) < FZ z := by
              obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (|M.θ| + p) / M.σ := ⟨_, rfl⟩
              obtain ⟨K, hK⟩ : ∃ K : ℝ, K = p * Real.exp (-Y ^ 2 / 2) / M.σε := ⟨_, rfl⟩
              have hK0 : 0 < K := by rw [hK]; positivity
              obtain ⟨us, hus⟩ : ∃ us : ℝ, us = -2 / K := ⟨_, rfl⟩
              have hus0 : us < 0 := by rw [hus]; exact div_neg_of_neg_of_pos (by norm_num) hK0
              obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (M.σε * us - |M.θ| - p) / sigmaV M := ⟨_, rfl⟩
              obtain ⟨c, hc⟩ : ∃ c : ℝ, c = p - rM M p * stdNormalCDF z := ⟨_, rfl⟩
              obtain ⟨vc, hvc⟩ : ∃ vc : ℝ, vc = M.postMean c + sigmaV M * z := ⟨_, rfl⟩
              have hzv : (vc - M.postMean c) / sigmaV M = z := by rw [hvc]; field_simp; ring
              have hpc : p = c + rM M p * stdNormalCDF ((vc - M.postMean c) / sigmaV M) := by rw [hzv, hc]; ring
              have hfe := hthrFeas c vc hpc
              refine ⟨z, ?_⟩
              have e1 : cZ z = c := by rw [hcZ, hc]
              have e2 : vZ z = vc := by rw [hvZ]; dsimp only; rw [e1, hvc]
              rw [hFZ]; dsimp only; rw [e1, e2]
              have hrMp : rM M p ≤ p := min_le_left _ _
              have hΦz := hCDFpos z
              have hΦz1 := hCDFle z
              have hpc0 : 0 < p - c := by rw [hc]; simp; positivity
              have hc0 : 0 ≤ c := by
                have := mul_le_mul_of_nonneg_left hΦz1 hrM.le
                rw [hc]; linarith
              have hcp : c ≤ p := by linarith
              have hτ0 : 0 ≤ M.tau := by unfold Model.tau; positivity
              have hτ1 : M.tau ≤ 1 := by
                unfold Model.tau; rw [div_le_one (by positivity)]; linarith [sq_nonneg M.σε]
              -- the cutoff quality sits far in the left tail
              obtain ⟨uc, huc⟩ : ∃ uc : ℝ, uc = (vc - c) / M.σε := ⟨_, rfl⟩
              have huc_le : uc ≤ us := by
                rw [huc, div_le_iff₀ hε, hvc, Model.postMean, hz]
                have e : M.tau * c + (1 - M.tau) * M.θ + sigmaV M * ((M.σε * us - |M.θ| - p) / sigmaV M) - c
                    = (1 - M.tau) * (M.θ - c) + (M.σε * us - |M.θ| - p) := by field_simp; ring
                rw [e]
                have h1 : (1 - M.tau) * (M.θ - c) ≤ |M.θ| + p := by
                  have : M.θ - c ≤ |M.θ| + p := by linarith [le_abs_self M.θ]
                  rcases le_or_gt 0 (M.θ - c) with h | h
                  · have := mul_le_mul_of_nonneg_right (show 1 - M.tau ≤ 1 by linarith) h
                    linarith
                  · have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1 - M.tau by linarith) h.le
                    linarith [abs_nonneg M.θ]
                linarith
              have hRuc : stdNormalCDF uc / stdNormalPDF uc ≤ K / 2 := by
                calc _ ≤ stdNormalCDF us / stdNormalPDF us := hmono.monotone huc_le
                  _ ≤ -1 / us := hRbound us hus0
                  _ = K / 2 := by rw [hus]; field_simp
              have hR0 : 0 ≤ stdNormalCDF uc / stdNormalPDF uc := (div_pos (hCDFpos _) (hPDFpos _)).le
              have hcalcPos : 0 < stdNormalPDF uc := hPDFpos uc
              -- the reward cost
              obtain ⟨t, ht⟩ : ∃ t : ℝ → ℝ, t = fun v => if v ≤ vc then rM M p else 0 := ⟨_, rfl⟩
              obtain ⟨Rc, hRc⟩ : ∃ Rc : ℝ, Rc = stdNormalCDF uc / stdNormalPDF uc := ⟨_, rfl⟩
              have htm : Measurable t := by rw [ht]; exact Measurable.ite measurableSet_Iic measurable_const measurable_const
              rw [← ht] at hfe ⊢
              have hkm : Measurable (fun v : ℝ => stdNormalCDF ((v - c) / M.σε)) := hCDFmeas.comp (by fun_prop)
              have hPDFmeas : Measurable stdNormalPDF := by unfold stdNormalPDF; fun_prop
              have hhm : Measurable (fun v : ℝ => stdNormalPDF ((v - c) / M.σε) / M.σε) :=
                (hPDFmeas.comp (by fun_prop)).div_const _
              have htb : ∀ v, |t v| ≤ rM M p := by
                intro v; rw [ht]; dsimp only; split_ifs <;> simp [abs_of_pos hrM, hrM.le]
              have hcost : ∫ v, t v * stdNormalCDF ((v - c) / M.σε) ∂M.prior
                  ≤ ∫ v, Rc * M.σε * (t v * (stdNormalPDF ((v - c) / M.σε) / M.σε)) ∂M.prior := by
                apply integral_mono
                · refine hintB _ (htm.mul hkm) (rM M p * 1) (fun v => ?_)
                  rw [abs_mul]
                  exact mul_le_mul (htb v) (abs_le.mpr ⟨by linarith [hCDFpos ((v - c) / M.σε)], hCDFle _⟩)
                    (abs_nonneg _) hrM.le
                · apply Integrable.const_mul
                  refine hintB _ (htm.mul hhm) (rM M p * (1 / M.σε)) (fun v => ?_)
                  rw [abs_mul]
                  refine mul_le_mul (htb v) ?_ (abs_nonneg _) hrM.le
                  rw [abs_div, abs_of_pos hε, abs_of_pos (hPDFpos _)]
                  exact div_le_div_of_nonneg_right (hPDFle _) hε.le
                · intro v
                  rw [ht]; dsimp only
                  split_ifs with hv
                  · have hle : (v - c) / M.σε ≤ uc := by rw [huc]; exact div_le_div_of_nonneg_right (by linarith) hε.le
                    have hmo := hmono.monotone hle
                    have hφ := hPDFpos ((v - c) / M.σε)
                    have e : stdNormalCDF ((v - c) / M.σε)
                        = stdNormalCDF ((v - c) / M.σε) / stdNormalPDF ((v - c) / M.σε) * stdNormalPDF ((v - c) / M.σε) := by
                      field_simp
                    rw [e]
                    have e2 : Rc * M.σε * (rM M p * (stdNormalPDF ((v - c) / M.σε) / M.σε))
                        = rM M p * (Rc * stdNormalPDF ((v - c) / M.σε)) := by field_simp
                    rw [e2]
                    apply mul_le_mul_of_nonneg_left _ hrM.le
                    rw [hRc]
                    exact mul_le_mul_of_nonneg_right hmo hφ.le
                  · simp
              have hcost2 : ∫ v, Rc * M.σε * (t v * (stdNormalPDF ((v - c) / M.σε) / M.σε)) ∂M.prior
                  = Rc * M.σε * (M.psi c * (p - c)) := by
                rw [integral_const_mul, hbayesI]
                congr 2
                have := hcondBB (rM M p) vc c
                unfold Model.condReward at this
                rw [ht, this, hzv]; rw [hc]; ring
              have hψ : M.psi c ≤ (1 / Real.sqrt (2 * Real.pi)) / M.σ := by
                unfold Model.psi stdNormalPDF
                apply div_le_div_of_nonneg_right _ hσ.le
                have : Real.exp (-((M.θ - c) / M.σ) ^ 2 / 2) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by have := sq_nonneg ((M.θ - c) / M.σ); linarith)
                have h0 : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
                calc 1 / Real.sqrt (2 * Real.pi) * Real.exp (-((M.θ - c) / M.σ) ^ 2 / 2)
                    ≤ 1 / Real.sqrt (2 * Real.pi) * 1 := mul_le_mul_of_nonneg_left this h0
                  _ = _ := mul_one _
              -- the price gain
              have hgain : (p - c) / M.σ * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-Y ^ 2 / 2))
                  ≤ stdNormalCDF ((M.θ - c) / M.σ) - stdNormalCDF ((M.θ - p) / M.σ) := by
                have := hΦdiff ((M.θ - p) / M.σ) ((M.θ - c) / M.σ) Y
                  (div_le_div_of_nonneg_right (by linarith) hσ.le) ?_ ?_
                · convert this using 2; field_simp; ring
                · rw [hY, abs_div, abs_of_pos hσ]; apply div_le_div_of_nonneg_right _ hσ.le
                  calc |M.θ - p| ≤ |M.θ| + |p| := abs_sub _ _
                    _ = |M.θ| + p := by rw [abs_of_pos hp0]
                · rw [hY, abs_div, abs_of_pos hσ]; apply div_le_div_of_nonneg_right _ hσ.le
                  calc |M.θ - c| ≤ |M.θ| + |c| := abs_sub _ _
                    _ ≤ |M.θ| + p := by rw [abs_of_nonneg hc0]; linarith
              rw [hprofit t c htm hfe.1.2, hconv]
              have hE : 0 < Real.exp (-Y ^ 2 / 2) := Real.exp_pos _
              have hs : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
              -- combine
              have h3 : Rc * M.σε * (M.psi c * (p - c)) ≤ K / 2 * M.σε * ((1 / Real.sqrt (2 * Real.pi)) / M.σ * (p - c)) := by
                rw [hRc]
                apply mul_le_mul (mul_le_mul_of_nonneg_right hRuc hε.le) (mul_le_mul_of_nonneg_right hψ hpc0.le)
                  (mul_nonneg (by unfold Model.psi; exact div_nonneg (hPDFpos _).le hσ.le) hpc0.le) (by positivity)
              have h4 : K / 2 * M.σε * ((1 / Real.sqrt (2 * Real.pi)) / M.σ * (p - c))
                  = p * ((p - c) / M.σ * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-Y ^ 2 / 2))) / 2 := by
                rw [hK]; field_simp
              have h5 : 0 < p * ((p - c) / M.σ * ((1 / Real.sqrt (2 * Real.pi)) * Real.exp (-Y ^ 2 / 2))) := by positivity
              have h6 := mul_le_mul_of_nonneg_left hgain hp0.le
              rw [mul_sub] at h6
              linarith [hcost, hcost2, h3, h4, h5, h6]
            have hrMp : rM M p ≤ p := min_le_left _ _
            have hFZint : ∀ z, FZ z = ∫ v, (p - (if v ≤ vZ z then rM M p else 0)) *
                stdNormalCDF ((v - cZ z) / M.σε) ∂M.prior := by
              intro z; rw [hFZ]; rfl
            obtain ⟨Fq, hFqdef⟩ : ∃ Fq : ℝ → ℝ → ℝ, Fq = fun q z =>
                q * ∫ v, stdNormalCDF ((v - (q - rM M p * stdNormalCDF z)) / M.σε) ∂M.prior -
                ∫ v, (if v ≤ M.postMean (q - rM M p * stdNormalCDF z) + sigmaV M * z then rM M p else 0) *
                  stdNormalCDF ((v - (q - rM M p * stdNormalCDF z)) / M.σε) ∂M.prior := ⟨_, rfl⟩
            have hFq : ∀ z, FZ z = Fq p z := by
              intro z
              rw [hFZ]; dsimp only
              rw [hprofit _ _ (hfeZ' z).1.1 (hfeZ' z).1.2, hFqdef, hvZ, hcZ]
            have hmono_q : ∀ d, 0 < d → d ≤ p - rM M p → ∀ z, Fq (p - d) z < Fq p z := by
              have hderivP : ∀ (B z q : ℝ),
                  HasDerivAt (fun q => q * stdNormalCDF ((M.θ - (q - B * stdNormalCDF z)) / M.σ) -
                    B * ∫ v in Set.Iic (M.postMean (q - B * stdNormalCDF z) + sigmaV M * z),
                      stdNormalCDF ((v - (q - B * stdNormalCDF z)) / M.σε) * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
                  (stdNormalCDF ((M.θ - (q - B * stdNormalCDF z)) / M.σ) - q * M.psi (q - B * stdNormalCDF z)
                    + B * (∫ v in Set.Iic (M.postMean (q - B * stdNormalCDF z) + sigmaV M * z),
                        stdNormalPDF ((v - (q - B * stdNormalCDF z)) / M.σε) / M.σε *
                          gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v)
                    - B * M.tau * (stdNormalCDF ((M.postMean (q - B * stdNormalCDF z) + sigmaV M * z
                          - (q - B * stdNormalCDF z)) / M.σε)
                        * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal (M.postMean (q - B * stdNormalCDF z) + sigmaV M * z))) q := by
                intro B z q
                have hθ := hM.σθ_pos
                have hε := hM.σε_pos
                have hσ : 0 < M.σ := by unfold Model.σ; positivity
                have hgI : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
                  refine this.congr (Eventually.of_forall fun z => ?_)
                  simp only; congr 1; ring
                have hPDFle : ∀ x, stdNormalPDF x ≤ 1 := by
                  intro x; unfold stdNormalPDF
                  have h1 : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg x; linarith)
                  have h2 : 1 ≤ Real.sqrt (2 * Real.pi) := by
                    rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
                  have h3 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
                  have := mul_le_mul h3 h1 (Real.exp_pos _).le zero_le_one
                  linarith
                have hPDFpos : ∀ x, 0 < stdNormalPDF x := by intro x; unfold stdNormalPDF; positivity
                have hΦe : stdNormalCDF = fun x => (1 / Real.sqrt (2 * Real.pi)) *
                    ((∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2)) + ∫ z in (0:ℝ)..x, Real.exp (-z ^ 2 / 2)) := by
                  funext x
                  unfold stdNormalCDF
                  rw [← intervalIntegral.integral_Iic_sub_Iic hgI.integrableOn hgI.integrableOn]
                  ring
                have hCDFcont : Continuous stdNormalCDF := by
                  rw [hΦe]
                  exact continuous_const.mul (continuous_const.add
                    (intervalIntegral.continuous_primitive (fun a b => hgI.intervalIntegrable) 0))
                have hCDFmeas : Measurable stdNormalCDF := hCDFcont.measurable
                obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (1 / Real.sqrt (2 * Real.pi)) * ∫ z, Real.exp (-z ^ 2 / 2) := ⟨_, rfl⟩
                have hCDFnn : ∀ x, 0 ≤ stdNormalCDF x := by
                  intro x; unfold stdNormalCDF
                  exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun z _ => (Real.exp_pos _).le)
                have hCDFle : ∀ x, stdNormalCDF x ≤ C := by
                  intro x; unfold stdNormalCDF; rw [hC]
                  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hgI
                    (Eventually.of_forall fun z => (Real.exp_pos _).le)) (by positivity)
                have hΦderiv : ∀ x, HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
                  intro x
                  rw [hΦe]
                  have := (((Continuous.integral_hasStrictDerivAt (f := fun z : ℝ => Real.exp (-z ^ 2 / 2))
                    (by fun_prop) 0 x).hasDerivAt).const_add
                      (∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2))).const_mul (1 / Real.sqrt (2 * Real.pi))
                  unfold stdNormalPDF
                  exact this
                have hΦlip : ∀ x y, |stdNormalCDF x - stdNormalCDF y| ≤ |x - y| := by
                  intro x y
                  have := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
                    (f := stdNormalCDF) (f' := stdNormalPDF) (C := 1)
                    (fun x _ => (hΦderiv x).hasDerivWithinAt)
                    (fun x _ => by rw [Real.norm_eq_abs, abs_of_pos (hPDFpos x)]; exact hPDFle x)
                    (Set.mem_univ y) (Set.mem_univ x)
                  simpa [Real.norm_eq_abs] using this
                have hPDFmeas : Measurable stdNormalPDF := by unfold stdNormalPDF; fun_prop
                obtain ⟨pdf, hpdf⟩ : ∃ pdf : ℝ → ℝ, pdf = gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal := ⟨_, rfl⟩
                have hpdfnn : ∀ v, 0 ≤ pdf v := by intro v; rw [hpdf]; exact gaussianPDFReal_nonneg _ _ _
                have hpdfint : Integrable pdf := by rw [hpdf]; exact integrable_gaussianPDFReal _ _
                have hpdfcont : Continuous pdf := by rw [hpdf]; unfold gaussianPDFReal; fun_prop
                obtain ⟨Pm, hPm⟩ : ∃ Pm : ℝ, Pm = (Real.sqrt (2 * Real.pi * (M.σθ ^ 2).toNNReal))⁻¹ := ⟨_, rfl⟩
                have hpdfle : ∀ v, pdf v ≤ Pm := by
                  intro v; rw [hpdf, hPm, gaussianPDFReal_def]
                  have : Real.exp (-(v - M.θ) ^ 2 / (2 * ((M.σθ ^ 2).toNNReal : ℝ))) ≤ 1 := by
                    apply Real.exp_le_one_iff.mpr
                    apply div_nonpos_of_nonpos_of_nonneg
                    · have := sq_nonneg (v - M.θ); linarith
                    · positivity
                  have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * (M.σθ ^ 2).toNNReal))⁻¹ := by positivity
                  calc _ ≤ (Real.sqrt (2 * Real.pi * (M.σθ ^ 2).toNNReal))⁻¹ * 1 := mul_le_mul_of_nonneg_left this h0
                    _ = _ := mul_one _
                have hPm0 : 0 ≤ Pm := (hpdfnn 0).trans (hpdfle 0)
                have hτ0 : 0 ≤ M.tau := by unfold Model.tau; positivity
                have hfi : ∀ b, Integrable (fun v => stdNormalCDF ((v - b) / M.σε) * pdf v) := by
                  intro b
                  refine Integrable.mono' (hpdfint.const_mul C)
                    ((hCDFmeas.comp (by fun_prop)).mul hpdfcont.measurable).aestronglyMeasurable
                    (Eventually.of_forall fun v => ?_)
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdfnn v), abs_of_nonneg (hCDFnn _)]
                  exact mul_le_mul_of_nonneg_right (hCDFle _) (hpdfnn v)
                obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun q => q - B * stdNormalCDF z := ⟨_, rfl⟩
                obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun q => M.postMean (c q) + sigmaV M * z := ⟨_, rfl⟩
                have hcd : ∀ q', c q' - c q = q' - q := by intro q'; rw [hc]; ring
                have hwd : ∀ q', w q' - w q = M.tau * (q' - q) := by
                  intro q'; rw [hw]; dsimp only; unfold Model.postMean; rw [← hcd q']; ring
                -- the three pieces
                obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ, A = fun q' => ∫ v in Set.Iic (w q),
                    stdNormalCDF ((v - c q') / M.σε) * pdf v := ⟨_, rfl⟩
                obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ → ℝ, B1 = fun q' => ∫ v in (w q)..(w q'),
                    stdNormalCDF ((v - c q) / M.σε) * pdf v := ⟨_, rfl⟩
                obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun q' => ∫ v in (w q)..(w q'),
                    (stdNormalCDF ((v - c q') / M.σε) - stdNormalCDF ((v - c q) / M.σε)) * pdf v := ⟨_, rfl⟩
                have hsplit : ∀ q', (∫ v in Set.Iic (w q'), stdNormalCDF ((v - c q') / M.σε) * pdf v)
                    = A q' + B1 q' + E q' := by
                  intro q'
                  rw [hA, hB1, hE]; dsimp only
                  have e : (fun v => (stdNormalCDF ((v - c q') / M.σε) - stdNormalCDF ((v - c q) / M.σε)) * pdf v)
                      = fun v => stdNormalCDF ((v - c q') / M.σε) * pdf v - stdNormalCDF ((v - c q) / M.σε) * pdf v := by
                    funext v; ring
                  rw [e, intervalIntegral.integral_sub (hfi _).intervalIntegrable (hfi _).intervalIntegrable]
                  have h1 := intervalIntegral.integral_Iic_sub_Iic (a := w q) (b := w q')
                    (hfi (c q')).integrableOn (hfi (c q')).integrableOn
                  linarith only [h1]
                have hAd : HasDerivAt A (-∫ v in Set.Iic (w q), stdNormalPDF ((v - c q) / M.σε) / M.σε * pdf v) q := by
                  rw [hA, ← integral_neg]
                  have hkmz : ∀ q', Measurable (fun v : ℝ => stdNormalCDF ((v - c q') / M.σε) * pdf v) := fun q' =>
                    (hCDFmeas.comp (by fun_prop)).mul hpdfcont.measurable
                  have hcq : ∀ q', HasDerivAt c 1 q' := by
                    intro q'; rw [hc]; exact ((hasDerivAt_id' q').sub_const _)
                  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun v => 1 / M.σε * pdf v)
                    (F' := fun q' v => -(stdNormalPDF ((v - c q') / M.σε) / M.σε * pdf v))
                    (s := Set.univ) Filter.univ_mem (Eventually.of_forall fun q' => (hkmz q').aestronglyMeasurable)
                    ((hfi _).integrableOn) ?_ ?_ ((hpdfint.const_mul _).integrableOn) ?_).2
                  · exact ((((hPDFmeas.comp (by fun_prop)).div_const _).mul hpdfcont.measurable).neg).aestronglyMeasurable
                  · refine Eventually.of_forall fun v q' _ => ?_
                    rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_div, abs_of_nonneg (hpdfnn v), abs_of_pos (hPDFpos _),
                      abs_of_pos hε]
                    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hPDFle _) hε.le) (hpdfnn v)
                  · refine Eventually.of_forall fun v q' _ => ?_
                    have h1 : HasDerivAt (fun q' => (v - c q') / M.σε) (-(1 / M.σε)) q' := by
                      have := ((hcq q').const_sub v).div_const M.σε
                      exact this.congr_deriv (by ring)
                    have := ((hΦderiv ((v - c q') / M.σε)).comp q' h1).mul_const (pdf v)
                    exact this.congr_deriv (by ring)
                have hB1d : HasDerivAt B1 (stdNormalCDF ((w q - c q) / M.σε) * pdf (w q) * M.tau) q := by
                  have hf1cont : Continuous (fun v => stdNormalCDF ((v - c q) / M.σε) * pdf v) :=
                    (hCDFcont.comp (by fun_prop)).mul hpdfcont
                  have hwq : HasDerivAt w M.tau q := by
                    rw [hw, hc]; unfold Model.postMean
                    have := ((((hasDerivAt_id' q).sub_const (B * stdNormalCDF z)).const_mul M.tau).add_const
                      ((1 - M.tau) * M.θ)).add_const (sigmaV M * z)
                    exact this.congr_deriv (by ring)
                  rw [hB1]
                  exact (hf1cont.integral_hasStrictDerivAt (w q) (w q)).hasDerivAt.comp q hwq
                have hEd : HasDerivAt E 0 q := by
                  have hE0 : E q = 0 := by rw [hE]; dsimp only; rw [intervalIntegral.integral_same]
                  have hbd : ∀ q', |E q'| ≤ (Pm / M.σε * M.tau) * |q' - q| ^ 2 := by
                    intro q'
                    rw [hE]; dsimp only
                    rw [← Real.norm_eq_abs]
                    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |q' - q| / M.σε * Pm)
                      (fun v _ => ?_)).trans (le_of_eq ?_)
                    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdfnn v)]
                      refine mul_le_mul ?_ (hpdfle v) (hpdfnn v) (div_nonneg (abs_nonneg _) hε.le)
                      refine (hΦlip _ _).trans (le_of_eq ?_)
                      rw [← sub_div, abs_div, abs_of_pos hε]
                      congr 1
                      rw [show v - c q' - (v - c q) = -(c q' - c q) by ring, abs_neg, hcd]
                    · rw [hwd, abs_mul, abs_of_nonneg hτ0]; ring
                  rw [hasDerivAt_iff_isLittleO]
                  have h2 : (fun q' => ‖q' - q‖ ^ 2) =o[𝓝 q] fun q' => q' - q :=
                    Asymptotics.isLittleO_pow_sub_sub q (m := 2) (by norm_num)
                  refine Asymptotics.IsBigO.trans_isLittleO ?_ h2
                  refine Asymptotics.IsBigO.of_bound (Pm / M.σε * M.tau) (Eventually.of_forall fun q' => ?_)
                  rw [hE0, smul_zero, sub_zero, sub_zero, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
                  exact hbd q'
                have hGd : HasDerivAt (fun q' => ∫ v in Set.Iic (w q'), stdNormalCDF ((v - c q') / M.σε) * pdf v)
                    (-(∫ v in Set.Iic (w q), stdNormalPDF ((v - c q) / M.σε) / M.σε * pdf v)
                      + stdNormalCDF ((w q - c q) / M.σε) * pdf (w q) * M.tau + 0) q := by
                  rw [show (fun q' => ∫ v in Set.Iic (w q'), stdNormalCDF ((v - c q') / M.σε) * pdf v)
                    = fun q' => A q' + B1 q' + E q' from funext hsplit]
                  exact (hAd.add hB1d).add hEd
                have hNd : HasDerivAt (fun q' => q' * stdNormalCDF ((M.θ - c q') / M.σ))
                    (stdNormalCDF ((M.θ - c q) / M.σ) - q * M.psi (c q)) q := by
                  have h1 : HasDerivAt (fun q' => (M.θ - c q') / M.σ) (-(1 / M.σ)) q := by
                    have hcq : HasDerivAt c 1 q := by rw [hc]; exact ((hasDerivAt_id' q).sub_const _)
                    have := (hcq.const_sub M.θ).div_const M.σ
                    exact this.congr_deriv (by ring)
                  have := (hasDerivAt_id' q).mul ((hΦderiv _).comp q h1)
                  unfold Model.psi
                  exact this.congr_deriv (by simp only [Function.comp_apply]; ring)
                have key := hNd.sub (hGd.const_mul B)
                rw [hpdf, hw, hc] at key
                beta_reduce at key
                exact key.congr_deriv (by ring)
              have hstarP : ∀ a T : ℝ, 0 ≤ a → 0 ≤ T → stdNormalCDF a - T * stdNormalPDF a ≤
                  Real.exp (a * T + T ^ 2 / 2) * (stdNormalCDF (a + T) + 1 - 2 * stdNormalCDF (T / 2)) := by
                intro a T ha hT
                have hs : 0 < Real.sqrt (2 * Real.pi) := by positivity
                have hgI : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
                  refine this.congr (Eventually.of_forall fun z => ?_)
                  simp only; congr 1; ring
                have htot : ∫ z : ℝ, Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
                  have := integral_gaussian (1/2 : ℝ)
                  rw [show Real.pi / (1/2) = 2 * Real.pi by ring] at this
                  rw [← this]; congr 1; funext z; congr 1; ring
                have hhalf : ∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2) = Real.sqrt (2 * Real.pi) / 2 := by
                  have h1 := integral_add_compl (measurableSet_Iic (a := (0:ℝ))) hgI
                  rw [Set.compl_Iic, htot] at h1
                  have h2 : ∫ z in Set.Ioi (0:ℝ), Real.exp (-z ^ 2 / 2) = ∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2) := by
                    have := integral_comp_neg_Ioi (0:ℝ) (fun z : ℝ => Real.exp (-z ^ 2 / 2))
                    simp only [neg_zero, neg_sq] at this
                    exact this
                  linarith
                have hΦ0 : stdNormalCDF 0 = 1 / 2 := by
                  unfold stdNormalCDF; rw [hhalf]; field_simp
                have hΦmono : Monotone stdNormalCDF := by
                  intro x y hxy
                  unfold stdNormalCDF
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact setIntegral_mono_set hgI.integrableOn (Eventually.of_forall fun z => (Real.exp_pos _).le)
                    (Set.Iic_subset_Iic.mpr hxy).eventuallyLE
                have hφint : Integrable stdNormalPDF := by
                  unfold stdNormalPDF; exact hgI.const_mul _
                have hφnn : ∀ x, 0 ≤ stdNormalPDF x := fun x => by unfold stdNormalPDF; positivity
                have hφtot : ∫ x, stdNormalPDF x = 1 := by
                  unfold stdNormalPDF; rw [integral_const_mul, htot]; field_simp
                have hshift : ∀ (g : ℝ → ℝ) (b : ℝ), ∫ x in Set.Iic b, g (x + T) = ∫ x in Set.Iic (b + T), g x := by
                  intro g b
                  rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic,
                    ← integral_add_right_eq_self (fun x => (Set.Iic (b + T)).indicator g x) T]
                  congr 1; funext x
                  by_cases hx : x ≤ b
                  · rw [Set.indicator_of_mem (show x ∈ Set.Iic b from hx),
                      Set.indicator_of_mem (show x + T ∈ Set.Iic (b + T) by simp [hx])]
                  · rw [Set.indicator_of_notMem (show x ∉ Set.Iic b by simpa using hx),
                      Set.indicator_of_notMem (show x + T ∉ Set.Iic (b + T) by simp; linarith [not_le.mp hx])]
                obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (a * T + T ^ 2 / 2) := ⟨_, rfl⟩
                obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => Real.exp (T * (a - x)) := ⟨_, rfl⟩
                have hpE : ∀ x, stdNormalPDF x * E x = K * stdNormalPDF (x + T) := by
                  intro x; rw [hE, hK]; unfold stdNormalPDF
                  rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
                  congr 2; ring
                have hφEint : Integrable (fun x => stdNormalPDF x * E x) := by
                  have := (hφint.comp_add_right T).const_mul K
                  refine this.congr (Eventually.of_forall fun x => ?_)
                  simp only; rw [hpE]
                have hF1 : ∀ b, ∫ x in Set.Iic b, stdNormalPDF x * E x = K * stdNormalCDF (b + T) := by
                  intro b
                  simp_rw [hpE]
                  rw [integral_const_mul, hshift (fun x => stdNormalPDF x) b]
                  unfold stdNormalCDF stdNormalPDF
                  rw [integral_const_mul]
                have hF2 : ∫ x, stdNormalPDF x * E x = K := by
                  simp_rw [hpE]
                  rw [integral_const_mul, integral_add_right_eq_self (fun x => stdNormalPDF x) T, hφtot, mul_one]
                have hxφint : Integrable (fun x => x * stdNormalPDF x) := by
                  have := (integrable_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).const_mul
                    (1 / Real.sqrt (2 * Real.pi))
                  refine this.congr (Eventually.of_forall fun x => ?_)
                  show 1 / Real.sqrt (2 * Real.pi) * (x * Real.exp (-(1 / 2) * x ^ 2)) = x * stdNormalPDF x
                  unfold stdNormalPDF
                  rw [show -(1/2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]; ring
                have hφderiv : ∀ x, HasDerivAt (fun x => -stdNormalPDF x) (x * stdNormalPDF x) x := by
                  intro x
                  unfold stdNormalPDF
                  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
                    have := ((hasDerivAt_pow 2 x).neg).div_const 2
                    exact this.congr_deriv (by ring)
                  have := (((Real.hasDerivAt_exp _).comp x h1).const_mul (1 / Real.sqrt (2 * Real.pi))).neg
                  refine this.congr_deriv ?_
                  ring
                have hφbot : Tendsto (fun x => -stdNormalPDF x) atBot (𝓝 0) := by
                  have h1 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atBot atBot := by
                    refine tendsto_atBot_mono' atBot ?_ tendsto_id
                    filter_upwards [eventually_le_atBot (-2 : ℝ)] with x hx
                    simp only [id]; nlinarith
                  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul (1 / Real.sqrt (2 * Real.pi))
                  have h3 := h2.neg
                  simp only [mul_zero, neg_zero] at h3
                  unfold stdNormalPDF
                  exact h3
                have hF3 : ∀ b, ∫ x in Set.Iic b, x * stdNormalPDF x = -stdNormalPDF b := by
                  intro b
                  have := integral_Iic_of_hasDerivAt_of_tendsto (f := fun x => -stdNormalPDF x)
                    (f' := fun x => x * stdNormalPDF x) (a := b) (m := 0)
                    (hφderiv b).continuousAt.continuousWithinAt (fun x _ => hφderiv x) hxφint.integrableOn hφbot
                  rw [this, sub_zero]
                have hF4 : ∫ x, x * stdNormalPDF x = 0 := by
                  have h := integral_neg_eq_self (fun x => x * stdNormalPDF x) volume
                  have e : (fun x : ℝ => -x * stdNormalPDF (-x)) = fun x => -(x * stdNormalPDF x) := by
                    funext x; unfold stdNormalPDF; rw [neg_sq]; ring
                  rw [e, integral_neg] at h
                  linarith
                -- the linear lower bound
                have hqint : Integrable (fun x => stdNormalPDF x * (1 + T * (a - x))) := by
                  have := (hφint.const_mul (1 + T * a)).sub (hxφint.const_mul T)
                  refine this.congr (Eventually.of_forall fun x => ?_)
                  simp only [Pi.sub_apply]; ring
                have hqeq : ∀ x, stdNormalPDF x * (1 + T * (a - x)) = (1 + T * a) * stdNormalPDF x - T * (x * stdNormalPDF x) := by
                  intro x; ring
                have hQ : ∀ b, ∫ x in Set.Iic b, stdNormalPDF x * (1 + T * (a - x))
                    = (1 + T * a) * stdNormalCDF b + T * stdNormalPDF b := by
                  intro b
                  simp_rw [hqeq]
                  rw [integral_sub ((hφint.const_mul _).integrableOn) ((hxφint.const_mul _).integrableOn),
                    integral_const_mul, integral_const_mul, hF3]
                  have : ∫ x in Set.Iic b, stdNormalPDF x = stdNormalCDF b := by
                    unfold stdNormalCDF stdNormalPDF; rw [integral_const_mul]
                  rw [this]; ring
                have hQu : ∫ x, stdNormalPDF x * (1 + T * (a - x)) = 1 + T * a := by
                  simp_rw [hqeq]
                  rw [integral_sub (hφint.const_mul _) (hxφint.const_mul _), integral_const_mul, integral_const_mul,
                    hF4, hφtot]; ring
                obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun x => stdNormalPDF x * E x - stdNormalPDF x * (1 + T * (a - x)) :=
                  ⟨_, rfl⟩
                have hkint : Integrable k := by rw [hk]; exact hφEint.sub hqint
                have hknn : 0 ≤ᵐ[volume] k := Eventually.of_forall fun x => by
                  rw [hk]; simp only [Pi.zero_apply]
                  rw [← mul_sub]
                  apply mul_nonneg (hφnn x)
                  rw [hE]; simp only
                  linarith [Real.add_one_le_exp (T * (a - x))]
                have hPk : ∀ s : Set ℝ, ∫ x in s, stdNormalPDF x * E x = (∫ x in s, stdNormalPDF x * (1 + T * (a - x))) + ∫ x in s, k x := by
                  intro s
                  have h := integral_sub (μ := volume.restrict s) hφEint.integrableOn hqint.integrableOn
                  beta_reduce at h
                  simp only [hk]; linarith
                have hk1 : ∫ x in Set.Iic (-(T/2)), k x ≤ ∫ x in Set.Iic a, k x :=
                  setIntegral_mono_set hkint.integrableOn (ae_restrict_of_ae hknn)
                    (Set.Iic_subset_Iic.mpr (by linarith)).eventuallyLE
                have hk2 : ∫ x in Set.Iic (-(T/2)), k x ≤ ∫ x, k x := setIntegral_le_integral hkint hknn
                have hPu : ∫ x, stdNormalPDF x * E x = (∫ x, stdNormalPDF x * (1 + T * (a - x))) + ∫ x, k x := by
                  have h := integral_sub hφEint hqint
                  beta_reduce at h
                  simp only [hk]; linarith
                have hA := hF1 a
                have hB := hF1 (-(T/2))
                rw [show -(T/2) + T = T / 2 by ring] at hB
                rw [hPk (Set.Iic a), hQ a] at hA
                rw [hPk (Set.Iic (-(T/2))), hQ (-(T/2))] at hB
                rw [hPu, hQu] at hF2
                -- elementary facts
                have hc1 : stdNormalCDF (-(T/2)) ≤ 1/2 := by rw [← hΦ0]; exact hΦmono (by linarith)
                have hc2 : stdNormalPDF (-(T/2)) ≤ stdNormalPDF 0 := by
                  unfold stdNormalPDF
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  apply Real.exp_le_exp.mpr; nlinarith
                have hc3 : 2 * stdNormalPDF 0 ≤ a * stdNormalCDF a + 2 * stdNormalPDF a := by
                  have hΦd : ∀ x, HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
                    intro x
                    have e : stdNormalCDF = fun x => (1 / Real.sqrt (2 * Real.pi)) *
                        ((∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2)) + ∫ z in (0:ℝ)..x, Real.exp (-z ^ 2 / 2)) := by
                      funext x
                      unfold stdNormalCDF
                      rw [← intervalIntegral.integral_Iic_sub_Iic hgI.integrableOn hgI.integrableOn]
                      ring
                    rw [e]
                    have := (((Continuous.integral_hasStrictDerivAt (f := fun z : ℝ => Real.exp (-z ^ 2 / 2))
                      (by fun_prop) 0 x).hasDerivAt).const_add
                        (∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2))).const_mul (1 / Real.sqrt (2 * Real.pi))
                    unfold stdNormalPDF
                    exact this
                  have hfd : ∀ x, HasDerivAt (fun x => x * stdNormalCDF x + 2 * stdNormalPDF x)
                      (stdNormalCDF x - x * stdNormalPDF x) x := by
                    intro x
                    have h1 := (hasDerivAt_id x).mul (hΦd x)
                    have h2 := (hφderiv x).const_mul (-2)
                    have := h1.add h2
                    have e : (fun x => x * stdNormalCDF x + 2 * stdNormalPDF x) =
                        (id * stdNormalCDF + fun y => -2 * -stdNormalPDF y) := by
                      funext y; simp only [Pi.mul_apply, Pi.add_apply, id]; ring
                    rw [e]; exact this.congr_deriv (by simp only [id]; ring)
                  have hmon := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0:ℝ))
                    (f := fun x => x * stdNormalCDF x + 2 * stdNormalPDF x)
                    (f' := fun x => stdNormalCDF x - x * stdNormalPDF x)
                    (fun x _ => (hfd x).continuousAt.continuousWithinAt)
                    (fun x _ => (hfd x).hasDerivWithinAt)
                    (fun x hx => by
                      rw [interior_Ici] at hx
                      have hx0 : 0 ≤ x := le_of_lt hx
                      have h1 : 1 / 2 ≤ stdNormalCDF x := by rw [← hΦ0]; exact hΦmono hx0
                      have h2 : x * Real.exp (-x ^ 2 / 2) ≤ 1 := by
                        have e1 := Real.add_one_le_exp (x ^ 2 / 2)
                        have e2 : x ≤ Real.exp (x ^ 2 / 2) := by nlinarith [sq_nonneg (x - 1)]
                        have e3 : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) = 1 := by
                          rw [← Real.exp_add]; simp [show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring]
                        nlinarith [Real.exp_pos (-x ^ 2 / 2)]
                      have h3 : 1 / Real.sqrt (2 * Real.pi) ≤ 1 / 2 := by
                        apply one_div_le_one_div_of_le (by norm_num)
                        rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith [Real.pi_gt_three]
                      have h4 : x * stdNormalPDF x ≤ 1 / 2 := by
                        unfold stdNormalPDF
                        have : x * (1 / Real.sqrt (2 * Real.pi) * Real.exp (-x ^ 2 / 2))
                            = 1 / Real.sqrt (2 * Real.pi) * (x * Real.exp (-x ^ 2 / 2)) := by ring
                        rw [this]
                        have h5 : 0 ≤ 1 / Real.sqrt (2 * Real.pi) := by positivity
                        nlinarith
                      show 0 ≤ stdNormalCDF x - x * stdNormalPDF x
                      linarith)
                  have := hmon (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha
                  simp only [zero_mul, zero_add] at this
                  linarith
                have hφneg : stdNormalPDF (-(T/2)) = stdNormalPDF (T/2) := by unfold stdNormalPDF; rw [neg_sq]
                -- assemble
                have hP1 : 0 ≤ (1 + T * a) * (1 - 2 * stdNormalCDF (-(T/2))) :=
                  mul_nonneg (by nlinarith) (by linarith)
                have hP2 : 0 ≤ T * (a * stdNormalCDF a + 2 * stdNormalPDF a - 2 * stdNormalPDF (-(T/2))) :=
                  mul_nonneg hT (by linarith)
                rw [← hK]
                have e : K * (stdNormalCDF (a + T) + 1 - 2 * stdNormalCDF (T / 2))
                    = K * stdNormalCDF (a + T) + K - 2 * (K * stdNormalCDF (T / 2)) := by ring
                rw [e]
                linarith [hA, hB, hF2, hk1, hk2, hP1, hP2]
              have hineqP : ∀ (α β ap z a : ℝ), 0 < α → 0 < β → α ^ 2 + β ^ 2 = 1 →
                  ap + Real.sqrt (2 * Real.pi) * (α / β) * stdNormalCDF z < a →
                  α * Real.exp (-z ^ 2 / 2) * (stdNormalCDF (α * a + β * z) / stdNormalPDF (α * a + β * z)) <
                    stdNormalCDF a / stdNormalPDF a + a - ap - stdNormalCDF ap / stdNormalPDF ap := by
                intro α β ap z a hα hβ hαβ ha
                have hstar := hstarP
                have hgI : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) := by
                  have := integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
                  refine this.congr (Eventually.of_forall fun z => ?_)
                  simp only; congr 1; ring
                have hint1 : ∀ u : ℝ, Integrable (fun s : ℝ => Real.exp (u * s - s ^ 2 / 2)) := by
                  intro u
                  have h0 := (integrable_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)).comp_sub_right u
                  have h1 := h0.const_mul (Real.exp (u ^ 2 / 2))
                  refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
                  simp only
                  rw [← Real.exp_add]; congr 1; ring
                have hIic : ∀ u, ∫ y in Set.Iic u, Real.exp (-y ^ 2 / 2) =
                    ∫ t in Set.Ici (0:ℝ), Real.exp (-(u - t) ^ 2 / 2) := by
                  intro u
                  rw [← integral_indicator measurableSet_Iic, ← integral_sub_left_eq_self _ volume u,
                    ← integral_indicator measurableSet_Ici]
                  congr 1; funext s
                  by_cases hs : (0:ℝ) ≤ s
                  · rw [Set.indicator_of_mem (show u - s ∈ Set.Iic u by simp [hs]),
                      Set.indicator_of_mem (show s ∈ Set.Ici (0:ℝ) from hs)]
                  · rw [Set.indicator_of_notMem (show u - s ∉ Set.Iic u by simp; linarith),
                      Set.indicator_of_notMem (show s ∉ Set.Ici (0:ℝ) by simpa using hs)]
                have hmills : ∀ u, stdNormalCDF u / stdNormalPDF u =
                    ∫ s in Set.Ici (0:ℝ), Real.exp (u * s - s ^ 2 / 2) := by
                  intro u
                  have hI : ∫ z in Set.Iic u, Real.exp (-z ^ 2 / 2)
                      = Real.exp (-u ^ 2 / 2) * ∫ s in Set.Ici (0:ℝ), Real.exp (u * s - s ^ 2 / 2) := by
                    rw [hIic, ← integral_const_mul]
                    congr 1; funext s
                    rw [← Real.exp_add]; congr 1; ring
                  unfold stdNormalCDF stdNormalPDF
                  rw [hI]
                  have : 0 < 1 / Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / 2) := by positivity
                  field_simp
                have hsq : 0 < Real.sqrt (2 * Real.pi) := by positivity
                have hsymm : ∀ t, stdNormalCDF (-t) = 1 - stdNormalCDF t := by
                  intro t
                  have htot : ∫ y, Real.exp (-y ^ 2 / 2) = Real.sqrt (2 * Real.pi) := by
                    have := integral_gaussian (1/2)
                    rw [show Real.pi / (1/2) = 2 * Real.pi by ring] at this
                    rw [← this]; congr 1; funext y; ring_nf
                  have hsplit := intervalIntegral.integral_Iic_add_Ioi (f := fun y => Real.exp (-y ^ 2 / 2)) (b := t)
                    (μ := volume) hgI.integrableOn hgI.integrableOn
                  have hneg : ∫ y in Set.Iic (-t), Real.exp (-y ^ 2 / 2) = ∫ y in Set.Ioi t, Real.exp (-y ^ 2 / 2) := by
                    rw [← integral_comp_neg_Ioi]; congr 1; funext y; ring_nf
                  unfold stdNormalCDF
                  rw [hneg]
                  rw [show ∫ y in Set.Ioi t, Real.exp (-y ^ 2 / 2) = Real.sqrt (2 * Real.pi) - ∫ y in Set.Iic t, Real.exp (-y ^ 2 / 2) by
                    rw [← htot, ← hsplit]; ring]
                  field_simp
                have hcov : ∀ (k : ℝ), 0 < k → ∀ f : ℝ → ℝ,
                    ∫ x in Set.Ici (0:ℝ), f (k * x) = k⁻¹ * ∫ x in Set.Ici (0:ℝ), f x := by
                  intro k hk f
                  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
                  have : (Set.Ici (0:ℝ)).indicator (fun x => f (k * x)) =
                      fun x => (Set.Ici (0:ℝ)).indicator f (k * x) := by
                    funext x
                    by_cases hx : 0 ≤ x
                    · rw [Set.indicator_of_mem (show x ∈ Set.Ici (0:ℝ) from hx),
                        Set.indicator_of_mem (show k * x ∈ Set.Ici (0:ℝ) from mul_nonneg hk.le hx)]
                    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (0:ℝ) by simpa using hx),
                        Set.indicator_of_notMem (show k * x ∉ Set.Ici (0:ℝ) by
                          simp only [Set.mem_Ici, not_le]; push_neg at hx; exact mul_neg_of_pos_of_neg hk hx)]
                  rw [this, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hk), smul_eq_mul]
                have hα0 : α ≠ 0 := hα.ne'
                obtain ⟨κ, hκd⟩ : ∃ κ : ℝ, κ = β / α := ⟨_, rfl⟩
                have hκ : 0 < κ := by rw [hκd]; positivity
                have hC2 : α * Real.exp (-z ^ 2 / 2) * (stdNormalCDF (α * a + β * z) / stdNormalPDF (α * a + β * z)) =
                    ∫ x in Set.Ici (0:ℝ), Real.exp (a * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2) := by
                  rw [hmills]
                  have h := hcov α⁻¹ (inv_pos.mpr hα) (fun s => Real.exp ((α * a + β * z) * s - s ^ 2 / 2))
                  rw [inv_inv] at h
                  rw [mul_comm α (Real.exp (-z ^ 2 / 2)), mul_assoc, ← h, ← integral_const_mul]
                  congr 1; funext x
                  rw [← Real.exp_add, ← Real.exp_add]; congr 1
                  rw [hκd]
                  field_simp
                  linear_combination x ^ 2 * hαβ
                obtain ⟨T, hT⟩ : ∃ T : ℝ, T = Real.sqrt (2 * Real.pi) * (α / β) * stdNormalCDF z := ⟨_, rfl⟩
                have hΦnn : ∀ t, 0 ≤ stdNormalCDF t := fun t => by
                  unfold stdNormalCDF
                  exact mul_nonneg (by positivity) (integral_nonneg fun _ => (Real.exp_pos _).le)
                have hT0 : 0 ≤ T := by rw [hT]; have := hΦnn z; positivity
                have hC3 : ∫ x in Set.Ici (0:ℝ), Real.exp (-(z - κ * x) ^ 2 / 2) = T := by
                  have h := hcov κ hκ (fun t => Real.exp (-(z - t) ^ 2 / 2))
                  rw [h, ← hIic z, hT, hκd]
                  unfold stdNormalCDF
                  field_simp
                rw [← hT] at ha
                obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ, s0 = ap + T := ⟨_, rfl⟩
                rw [hC2, hmills a, hmills ap]
                have hw1 : ∀ x, Real.exp (-(z - κ * x) ^ 2 / 2) ≤ 1 := fun x =>
                  Real.exp_le_one_iff.mpr (by have := sq_nonneg (z - κ * x); linarith)
                have hwI : IntegrableOn (fun x => Real.exp (-(z - κ * x) ^ 2 / 2)) (Set.Ici (0:ℝ)) := by
                  have := (hgI.comp_sub_right z).comp_mul_left' hκ.ne'
                  refine (this.congr (Eventually.of_forall fun x => ?_)).integrableOn
                  simp only; congr 1; ring
                have hEw : ∀ s, IntegrableOn (fun x => Real.exp (s * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2))
                    (Set.Ici (0:ℝ)) := by
                  intro s
                  refine Integrable.mono' (hint1 s).integrableOn (Continuous.aestronglyMeasurable (by fun_prop))
                    (Eventually.of_forall fun x => ?_)
                  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
                  exact mul_le_of_le_one_right (Real.exp_pos _).le (hw1 x)
                have hm1 : (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2)) -
                    (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2)) ≤
                    (∫ x in Set.Ici (0:ℝ), Real.exp (a * x - x ^ 2 / 2)) -
                    (∫ x in Set.Ici (0:ℝ), Real.exp (a * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2)) := by
                  rw [← integral_sub (hint1 s0).integrableOn (hEw s0), ← integral_sub (hint1 a).integrableOn (hEw a)]
                  refine setIntegral_mono_on (((hint1 s0).integrableOn).sub (hEw s0)) (((hint1 a).integrableOn).sub (hEw a))
                    measurableSet_Ici fun x hx => ?_
                  simp only [Set.mem_Ici] at hx
                  have hE : Real.exp (s0 * x - x ^ 2 / 2) ≤ Real.exp (a * x - x ^ 2 / 2) :=
                    Real.exp_le_exp.mpr (by nlinarith)
                  nlinarith [mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 (hw1 x))]
                have hPsi : 0 ≤ (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2)) -
                    (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2)) + T -
                    ∫ x in Set.Ici (0:ℝ), Real.exp (ap * x - x ^ 2 / 2) := by
                  rcases le_total ap 0 with hap | hap
                  · have hsum : ∫ x in Set.Ici (0:ℝ), (Real.exp (s0 * x - x ^ 2 / 2) -
                          Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2) +
                          Real.exp (-(z - κ * x) ^ 2 / 2) - Real.exp (ap * x - x ^ 2 / 2)) =
                        (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2)) -
                        (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2)) +
                        (∫ x in Set.Ici (0:ℝ), Real.exp (-(z - κ * x) ^ 2 / 2)) -
                        ∫ x in Set.Ici (0:ℝ), Real.exp (ap * x - x ^ 2 / 2) := by
                      have i2 : IntegrableOn (fun x => Real.exp (s0 * x - x ^ 2 / 2) -
                          Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2)) (Set.Ici (0:ℝ)) :=
                        ((hint1 s0).integrableOn).sub (hEw s0)
                      have i1 : IntegrableOn (fun x => Real.exp (s0 * x - x ^ 2 / 2) -
                          Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2) +
                          Real.exp (-(z - κ * x) ^ 2 / 2)) (Set.Ici (0:ℝ)) := i2.add hwI
                      rw [integral_sub i1 (hint1 ap).integrableOn, integral_add i2 hwI,
                        integral_sub (hint1 s0).integrableOn (hEw s0)]
                    rw [hC3] at hsum
                    rw [← hsum]
                    refine setIntegral_nonneg measurableSet_Ici fun x hx => ?_
                    simp only [Set.mem_Ici] at hx
                    have hE : Real.exp (ap * x - x ^ 2 / 2) ≤ Real.exp (s0 * x - x ^ 2 / 2) :=
                      Real.exp_le_exp.mpr (by nlinarith)
                    have hE1 : Real.exp (ap * x - x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
                    have hw0 := (Real.exp_pos (-(z - κ * x) ^ 2 / 2)).le
                    nlinarith [mul_le_mul_of_nonneg_right hE (sub_nonneg.2 (hw1 x)), mul_nonneg hw0 (sub_nonneg.2 hE1)]
                  · obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.exp (s0 ^ 2 / 2 - T ^ 2 / 8) := ⟨_, rfl⟩
                    have hl0 : 0 ≤ s0 - T / 2 := by rw [hs0]; linarith
                    have hpt : ∀ x, Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2) ≤
                        M * Real.exp (-(z - κ * x) ^ 2 / 2) + (Set.Icc (s0 - T / 2) (s0 + T / 2)).indicator
                          (fun x => Real.exp (s0 * x - x ^ 2 / 2) - M) x := by
                      intro x
                      have hw0 := (Real.exp_pos (-(z - κ * x) ^ 2 / 2)).le
                      by_cases hx : x ∈ Set.Icc (s0 - T / 2) (s0 + T / 2)
                      · rw [Set.indicator_of_mem hx]
                        obtain ⟨h1, h2⟩ := hx
                        have hEM : M ≤ Real.exp (s0 * x - x ^ 2 / 2) := by
                          rw [hM]; apply Real.exp_le_exp.mpr; nlinarith
                        nlinarith [mul_nonneg (sub_nonneg.2 hEM) (sub_nonneg.2 (hw1 x))]
                      · rw [Set.indicator_of_notMem hx, add_zero]
                        have hEM : Real.exp (s0 * x - x ^ 2 / 2) ≤ M := by
                          rw [hM]; apply Real.exp_le_exp.mpr
                          simp only [Set.mem_Icc, not_and_or, not_le] at hx
                          rcases hx with hx | hx <;> nlinarith
                        exact mul_le_mul_of_nonneg_right hEM hw0
                    have hsub : Set.Icc (s0 - T / 2) (s0 + T / 2) ⊆ Set.Ici (0:ℝ) := fun x hx => le_trans hl0 hx.1
                    have hindI : IntegrableOn ((Set.Icc (s0 - T / 2) (s0 + T / 2)).indicator
                        (fun x => Real.exp (s0 * x - x ^ 2 / 2) - M)) (Set.Ici (0:ℝ)) :=
                      ((Continuous.integrableOn_Icc (by fun_prop)).integrable_indicator measurableSet_Icc).integrableOn
                    have hbt : (∫ x in Set.Ici (0:ℝ), Real.exp (s0 * x - x ^ 2 / 2) * Real.exp (-(z - κ * x) ^ 2 / 2)) ≤
                        ∫ x in Set.Icc (s0 - T / 2) (s0 + T / 2), Real.exp (s0 * x - x ^ 2 / 2) := by
                      calc _ ≤ ∫ x in Set.Ici (0:ℝ), (M * Real.exp (-(z - κ * x) ^ 2 / 2) +
                            (Set.Icc (s0 - T / 2) (s0 + T / 2)).indicator
                              (fun x => Real.exp (s0 * x - x ^ 2 / 2) - M) x) :=
                            setIntegral_mono_on (hEw s0) ((hwI.const_mul M).add hindI) measurableSet_Ici
                              fun x _ => hpt x
                        _ = M * T + ∫ x in Set.Icc (s0 - T / 2) (s0 + T / 2), (Real.exp (s0 * x - x ^ 2 / 2) - M) := by
                            rw [integral_add (hwI.const_mul M) hindI, integral_const_mul, hC3,
                              setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
                        _ = _ := by
                            rw [integral_sub (Continuous.integrableOn_Icc (by fun_prop)) (continuous_const.integrableOn_Icc),
                              setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
                            ring
                    have hC4 : ∫ x in Set.Icc (s0 - T / 2) (s0 + T / 2), Real.exp (s0 * x - x ^ 2 / 2) =
                        Real.exp (s0 ^ 2 / 2) * Real.sqrt (2 * Real.pi) *
                          (stdNormalCDF (T / 2) - stdNormalCDF (-(T / 2))) := by
                      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
                      have he : ∀ x, Real.exp (s0 * x - x ^ 2 / 2) = Real.exp (s0 ^ 2 / 2) * Real.exp (-(x - s0) ^ 2 / 2) := by
                        intro x; rw [← Real.exp_add]; congr 1; ring
                      simp_rw [he]
                      rw [intervalIntegral.integral_const_mul]
                      have hshift := intervalIntegral.integral_comp_sub_right (fun y => Real.exp (-y ^ 2 / 2)) s0
                        (a := s0 - T / 2) (b := s0 + T / 2)
                      rw [hshift, show s0 - T / 2 - s0 = -(T / 2) by ring, show s0 + T / 2 - s0 = T / 2 by ring,
                        ← intervalIntegral.integral_Iic_sub_Iic hgI.integrableOn hgI.integrableOn]
                      unfold stdNormalCDF
                      field_simp
                    have h1s : Real.sqrt (2 * Real.pi) * (1 / Real.sqrt (2 * Real.pi)) = 1 := by field_simp
                    have hRform : ∀ t, stdNormalCDF t / stdNormalPDF t =
                        Real.sqrt (2 * Real.pi) * Real.exp (t ^ 2 / 2) * stdNormalCDF t := by
                      intro t
                      have he : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
                        rw [← Real.exp_add, show -t ^ 2 / 2 + t ^ 2 / 2 = 0 by ring, Real.exp_zero]
                      unfold stdNormalPDF
                      rw [div_eq_iff (by positivity)]
                      linear_combination (-(stdNormalCDF t * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2))) * h1s
                        + (-(stdNormalCDF t)) * he
                    have hst := hstar ap T hap hT0
                    rw [← hs0] at hst
                    have hK1 : Real.sqrt (2 * Real.pi) * Real.exp (ap ^ 2 / 2) * stdNormalPDF ap = 1 := by
                      unfold stdNormalPDF
                      have he : Real.exp (ap ^ 2 / 2) * Real.exp (-ap ^ 2 / 2) = 1 := by
                        rw [← Real.exp_add, show ap ^ 2 / 2 + -ap ^ 2 / 2 = 0 by ring, Real.exp_zero]
                      linear_combination (Real.exp (ap ^ 2 / 2) * Real.exp (-ap ^ 2 / 2)) * h1s + he
                    have hK2 : Real.exp (ap ^ 2 / 2) * Real.exp (ap * T + T ^ 2 / 2) = Real.exp (s0 ^ 2 / 2) := by
                      rw [← Real.exp_add, hs0]; congr 1; ring
                    have hKpos : 0 ≤ Real.sqrt (2 * Real.pi) * Real.exp (ap ^ 2 / 2) := by positivity
                    have h := mul_le_mul_of_nonneg_left hst hKpos
                    have e1 : Real.sqrt (2 * Real.pi) * Real.exp (ap ^ 2 / 2) * (stdNormalCDF ap - T * stdNormalPDF ap) =
                        Real.sqrt (2 * Real.pi) * Real.exp (ap ^ 2 / 2) * stdNormalCDF ap - T := by
                      linear_combination (-T) * hK1
                    have e2 : Real.sqrt (2 * Real.pi) * Real.exp (ap ^ 2 / 2) * (Real.exp (ap * T + T ^ 2 / 2) *
                        (stdNormalCDF s0 + 1 - 2 * stdNormalCDF (T / 2))) =
                        Real.sqrt (2 * Real.pi) * Real.exp (s0 ^ 2 / 2) * (stdNormalCDF s0 + 1 - 2 * stdNormalCDF (T / 2)) := by
                      rw [← hK2]; ring
                    have hR0 := hmills s0
                    have hRap := hmills ap
                    rw [hRform] at hR0 hRap
                    have hsy := hsymm (T / 2)
                    rw [← hR0, ← hRap]
                    rw [hC4, hsy] at hbt
                    nlinarith [h, e1, e2, hbt]
                linarith [hm1, hPsi]
              intro d hd hdle z
              -- the spread bound binds
              have hrMB : rM M p = spreadBound M := by
                unfold rM; apply min_eq_right
                by_contra hlt; push_neg at hlt
                have : rM M p = p := min_eq_left hlt.le
                linarith
              have hΦd : ∀ x, HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
                intro x
                have hg := hgI
                have e := hΦe
                rw [e]
                have := (((Continuous.integral_hasStrictDerivAt (f := fun z : ℝ => Real.exp (-z ^ 2 / 2))
                  (by fun_prop) 0 x).hasDerivAt).const_add
                    (∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2))).const_mul (1 / Real.sqrt (2 * Real.pi))
                unfold stdNormalPDF
                exact this
              -- market-price first-order condition
              obtain ⟨ap, hap⟩ : ∃ ap : ℝ, ap = (M.θ - p) / M.σ := ⟨_, rfl⟩
              have hFOC : p = M.σ * (stdNormalCDF ap / stdNormalPDF ap) := by
                have hd1 : HasDerivAt (fun x => x * stdNormalCDF ((M.θ - x) / M.σ))
                    (1 * stdNormalCDF ((M.θ - p) / M.σ) + p * (stdNormalPDF ((M.θ - p) / M.σ) * (-1 / M.σ))) p := by
                  have h1 : HasDerivAt (fun x : ℝ => (M.θ - x) / M.σ) (-1 / M.σ) p := by
                    have := ((hasDerivAt_id p).const_sub M.θ).div_const M.σ
                    simpa using this
                  exact (hasDerivAt_id p).mul ((hΦd _).comp p h1)
                have hmax : IsLocalMax (fun x => x * stdNormalCDF ((M.θ - x) / M.σ)) p :=
                  Filter.eventually_of_mem (Ioi_mem_nhds hp0) fun x hx => hp x (le_of_lt hx)
                have h0 := hmax.hasDerivAt_eq_zero hd1
                rw [← hap] at h0
                have hφ := hPDFpos ap
                field_simp at h0 ⊢
                linarith
              -- model identities
              have hσsq : M.σ ^ 2 = M.σε ^ 2 + M.σθ ^ 2 := by unfold Model.σ; rw [Real.sq_sqrt]; positivity
              have hσv_eq : sigmaV M = M.σε * M.σθ / M.σ := by
                unfold sigmaV Model.σv2
                rw [← hσsq]
                rw [show M.σε ^ 2 * M.σθ ^ 2 / M.σ ^ 2 = (M.σε * M.σθ / M.σ) ^ 2 by ring]
                exact Real.sqrt_sq (by positivity)
              have hτ : M.tau = M.σθ ^ 2 / M.σ ^ 2 := by unfold Model.tau; rw [hσsq]
              have hK : rM M p * M.tau * M.σε * stdNormalPDF z / sigmaV M = M.σε * Real.exp (-z ^ 2 / 2) := by
                rw [hrMB, hτ, hσv_eq]; unfold spreadBound stdNormalPDF
                have : 0 < Real.sqrt (2 * Real.pi) := by positivity
                field_simp
              have hps : ∀ (a : ℝ) (g : ℝ → ℝ), ∫ v, (if v ≤ a then (1:ℝ) else 0) * g v ∂M.prior
                  = ∫ v in Set.Iic a, g v * gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v := by
                intro a g
                unfold Model.prior
                rw [integral_gaussianReal_eq_integral_smul hθ2ne, ← integral_indicator measurableSet_Iic]
                congr 1; funext v
                by_cases hv : v ≤ a
                · simp [hv]; ring
                · simp [hv]
              -- Fq as the closed form of deriv_piece
              obtain ⟨Fh, hFh⟩ : ∃ Fh : ℝ → ℝ, Fh = fun q => q * stdNormalCDF ((M.θ - (q - rM M p * stdNormalCDF z)) / M.σ) -
                    rM M p * ∫ v in Set.Iic (M.postMean (q - rM M p * stdNormalCDF z) + sigmaV M * z),
                      stdNormalCDF ((v - (q - rM M p * stdNormalCDF z)) / M.σε) *
                        gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v := ⟨_, rfl⟩
              have hFqFh : ∀ q, Fq q z = Fh q := by
                intro q
                rw [hFqdef, hFh]; dsimp only
                rw [hconv, ← hps, ← integral_const_mul]
                congr 2; funext v
                by_cases hv : v ≤ M.postMean (q - rM M p * stdNormalCDF z) + sigmaV M * z <;> simp [hv]
              have hDpos : ∀ q, q < p → 0 < deriv Fh q := by
                intro q hq
                rw [hFh, (hderivP (rM M p) z q).deriv]
                obtain ⟨c, hc⟩ : ∃ c, c = q - rM M p * stdNormalCDF z := ⟨_, rfl⟩
                obtain ⟨w, hw⟩ : ∃ w, w = M.postMean c + sigmaV M * z := ⟨_, rfl⟩
                rw [← hc, ← hw]
                have hwz : (w - M.postMean c) / sigmaV M = z := by
                  rw [hw, add_sub_cancel_left, mul_div_cancel_left₀ _ hσv.ne']
                -- the integral term
                have hI : ∫ v in Set.Iic w, stdNormalPDF ((v - c) / M.σε) / M.σε *
                    gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal v = M.psi c * stdNormalCDF z := by
                  rw [← hps, hbayesI c (fun v => if v ≤ w then (1:ℝ) else 0)]
                  have e := hcondBB 1 w c
                  unfold Model.condReward at e
                  rw [e, hwz, one_mul]
                rw [hI]
                -- the boundary density
                obtain ⟨u, hu⟩ : ∃ u, u = (w - c) / M.σε := ⟨_, rfl⟩
                rw [← hu]
                have hP : gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal w * (stdNormalPDF u / M.σε)
                    = M.psi c * (stdNormalPDF z / sigmaV M) := by
                  have e := hbayes c w
                  rw [hφsymm, ← hu] at e
                  rw [e]
                  congr 1
                  rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by rw [hσv2]; positivity), hσv2, ← hwz]
                  unfold stdNormalPDF
                  rw [show 2 * Real.pi * sigmaV M ^ 2 = (Real.sqrt (2 * Real.pi) * sigmaV M) ^ 2 by
                    rw [mul_pow, Real.sq_sqrt (by positivity)], Real.sqrt_sq (by positivity)]
                  have : 0 < Real.sqrt (2 * Real.pi) := by positivity
                  rw [div_pow]
                  field_simp
                -- reduce to the real inequality
                obtain ⟨a1, ha1⟩ : ∃ a1, a1 = (M.θ - c) / M.σ := ⟨_, rfl⟩
                have hpsi : M.psi c = stdNormalPDF a1 / M.σ := by
                  unfold Model.psi; rw [ha1]
                have huα : u = (M.σε / M.σ) * a1 + (M.σθ / M.σ) * z := by
                  rw [hu, hw, ha1]; unfold Model.postMean; rw [hτ, hσv_eq]
                  field_simp
                  rw [hσsq]; ring
                have hαβ : (M.σε / M.σ) ^ 2 + (M.σθ / M.σ) ^ 2 = 1 := by
                  rw [div_pow, div_pow, ← add_div, ← hσsq]; field_simp
                have hcond : ap + Real.sqrt (2 * Real.pi) * ((M.σε / M.σ) / (M.σθ / M.σ)) * stdNormalCDF z < a1 := by
                  have e1 : Real.sqrt (2 * Real.pi) * ((M.σε / M.σ) / (M.σθ / M.σ)) * stdNormalCDF z
                      = rM M p * stdNormalCDF z / M.σ := by
                    rw [hrMB]; unfold spreadBound; field_simp
                  rw [e1, hap, ha1, hc]
                  rw [← add_div, div_lt_div_iff_of_pos_right hσ]
                  linarith
                have key := hineqP _ _ ap z a1 (div_pos hε hσ) (div_pos hθ hσ) hαβ hcond
                rw [← huα] at key
                -- key : (σε/σ) e^{-z²/2} R(u) < R(a1) + a1 - ap - R(ap)
                have hφu := hPDFpos u
                have hφa := hPDFpos a1
                have hpsipos : 0 < M.psi c := by rw [hpsi]; exact div_pos hφa hσ
                have hPw : gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal w
                    = M.psi c * (stdNormalPDF z / sigmaV M) / (stdNormalPDF u / M.σε) := by
                  rw [← hP]; field_simp
                rw [hPw]
                have hθc : M.θ - c = M.σ * a1 := by rw [ha1]; field_simp
                have hθp : M.θ - p = M.σ * ap := by rw [hap]; field_simp
                -- final algebra
                have hq : q = c + rM M p * stdNormalCDF z := by rw [hc]; ring
                have hK' := hK
                rw [hq]
                have hcd : (M.θ - c) / M.σ = a1 := ha1.symm
                rw [hcd]
                set R1 := stdNormalCDF a1 / stdNormalPDF a1 with hR1
                set Ru := stdNormalCDF u / stdNormalPDF u with hRu
                set Rp := stdNormalCDF ap / stdNormalPDF ap with hRp
                have hN : stdNormalCDF a1 = R1 * stdNormalPDF a1 := by rw [hR1]; field_simp
                have hNu : stdNormalCDF u = Ru * stdNormalPDF u := by rw [hRu]; field_simp
                rw [hN, hNu, hpsi]
                -- goal is now a rational expression; multiply out
                have hpos : 0 < stdNormalPDF a1 / M.σ := div_pos hφa hσ
                have h3 : M.σ * (M.σε / M.σ * Real.exp (-z ^ 2 / 2) * Ru)
                    < M.σ * (R1 + a1 - ap - Rp) := mul_lt_mul_of_pos_left key hσ
                have h4 : M.σ * (M.σε / M.σ * Real.exp (-z ^ 2 / 2) * Ru) = M.σε * Real.exp (-z ^ 2 / 2) * Ru := by
                  field_simp
                have h5 : M.σ * (R1 + a1 - ap - Rp) = M.σ * R1 - c := by
                  have : c = M.θ - M.σ * a1 := by linarith
                  rw [this]; rw [hFOC] at hθp
                  have : M.θ = M.σ * Rp + M.σ * ap := by linarith
                  rw [this]; ring
                rw [h4, h5] at h3
                have h6 : rM M p * M.tau * (Ru * stdNormalPDF u *
                    (stdNormalPDF a1 / M.σ * (stdNormalPDF z / sigmaV M) / (stdNormalPDF u / M.σε)))
                    = stdNormalPDF a1 / M.σ * (M.σε * Real.exp (-z ^ 2 / 2) * Ru) := by
                  rw [← hK]; field_simp
                have h7 : R1 * stdNormalPDF a1 - (c + rM M p * stdNormalCDF z) * (stdNormalPDF a1 / M.σ) +
                    rM M p * (stdNormalPDF a1 / M.σ * stdNormalCDF z)
                    = stdNormalPDF a1 / M.σ * (M.σ * R1 - c) := by field_simp; ring
                rw [h6]
                have h8 := mul_lt_mul_of_pos_left h3 hpos
                linarith [h7, h8]
              have hcont : Continuous Fh := by
                rw [continuous_iff_continuousAt]; intro q
                rw [hFh]; exact (hderivP (rM M p) z q).continuousAt
              have hsm : StrictMonoOn Fh (Set.Icc (p - d) p) := by
                apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn
                intro x hx
                rw [interior_Icc] at hx
                exact hDpos x hx.2
              rw [hFqFh, hFqFh]
              exact hsm ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
            have hfloor : ∀ r c, FeasibleSC M p r c → (∃ v, rM M p < r v) → ∃ z, M.expectedProfit p r c < FZ z := by
              intro r c hfe hv
              obtain ⟨⟨hr, hrb⟩, hspr, hcon⟩ := hfe
              obtain ⟨v0, hv0⟩ := hv
              have hbdd : BddAbove (Set.range r) := ⟨p, by rintro _ ⟨v, rfl⟩; exact (hrb v).2⟩
              obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (⨆ v, r v) - rM M p := ⟨_, rfl⟩
              have hdpos : 0 < d := by rw [hd]; have := le_ciSup hbdd v0; linarith
              have hdle : d ≤ p - rM M p := by
                rw [hd]; have : (⨆ v, r v) ≤ p := ciSup_le fun v => (hrb v).2
                linarith
              have hrMB : rM M p = spreadBound M := by
                unfold rM; apply min_eq_right
                by_contra hlt; push_neg at hlt
                have : rM M p = p := min_eq_left hlt.le
                linarith [(hrb v0).2]
              have hlo : ∀ w, d ≤ r w := by
                intro w; rw [hd]
                have : (⨆ v, r v) ≤ r w + rM M p := ciSup_le fun v => by have := hspr v w; rw [← hrMB] at this; linarith
                linarith
              have hhi : ∀ w, r w ≤ d + rM M p := by intro w; rw [hd]; have := le_ciSup hbdd w; linarith
              have := hpostprob c
              have hrint : Integrable r (M.posterior c) :=
                Integrable.of_bound hr.aestronglyMeasurable p (Eventually.of_forall fun v => by
                  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hrb v).1, hp0], (hrb v).2⟩)
              obtain ⟨z1, hz1⟩ := hkey
              have hz1' := hFq z1
              obtain ⟨m, hm⟩ : ∃ m : ℝ, m = M.condReward r c - d := ⟨_, rfl⟩
              have hE0 : ∫ v, (r v - d) ∂M.posterior c = m := by
                rw [integral_sub hrint (integrable_const _), hm]; simp [Model.condReward]
              have hint0 : Integrable (fun v => r v - d) (M.posterior c) := hrint.sub (integrable_const _)
              have hm0 : 0 ≤ m := by rw [← hE0]; exact integral_nonneg fun v => by show (0:ℝ) ≤ r v - d; linarith [hlo v]
              have hm1 : m ≤ rM M p := by
                have : ∫ v, (r v - d) ∂M.posterior c ≤ ∫ _v, rM M p ∂M.posterior c :=
                  integral_mono hint0 (integrable_const _) fun v => by linarith [hhi v]
                rw [hE0] at this; simpa using this
              have hcm : c = p - d - m := by rw [hm]; linarith
              have hconstcase : ∀ a, (r =ᵐ[M.posterior c] fun _ => a) → c = p - a → 0 ≤ c →
                  M.expectedProfit p r c < FZ z1 := by
                intro a hae hca hc0
                have h1 := hconstProfit r c a hr hrb hae
                have h2 := hp c hc0
                rw [show p - a = c by linarith] at h1
                linarith
              have hkm : Measurable (fun v : ℝ => stdNormalCDF ((v - c) / M.σε)) := hCDFmeas.comp (by fun_prop)
              have hkb : ∀ v : ℝ, |stdNormalCDF ((v - c) / M.σε)| ≤ 1 :=
                fun v => abs_le.mpr ⟨by linarith [hCDFpos ((v - c) / M.σε)], hCDFle _⟩
              have hr0m : Measurable (fun v => r v - d) := hr.sub measurable_const
              have hr0b : ∀ v, r v - d ∈ Set.Icc 0 (rM M p) := fun v => ⟨by linarith [hlo v], by linarith [hhi v]⟩
              have hsplit : M.expectedProfit p r c = (p - d) * ∫ v, stdNormalCDF ((v - c) / M.σε) ∂M.prior
                  - ∫ v, (r v - d) * stdNormalCDF ((v - c) / M.σε) ∂M.prior := by
                rw [hprofit r c hr hrb]
                have h1 : ∫ v, (r v - d) * stdNormalCDF ((v - c) / M.σε) ∂M.prior
                    = ∫ v, r v * stdNormalCDF ((v - c) / M.σε) ∂M.prior
                      - ∫ v, d * stdNormalCDF ((v - c) / M.σε) ∂M.prior := by
                  rw [← integral_sub]
                  · congr 1; funext v; ring
                  · refine hintB _ (hr.mul hkm) p (fun v => ?_)
                    rw [abs_mul]
                    calc |r v| * |stdNormalCDF ((v - c) / M.σε)| ≤ p * 1 :=
                          mul_le_mul (abs_le.mpr ⟨by linarith [(hrb v).1, hp0], (hrb v).2⟩) (hkb v)
                            (abs_nonneg _) hp0.le
                      _ = p := mul_one p
                  · exact (hintB _ hkm 1 hkb).const_mul d
                rw [h1, integral_const_mul]; ring
              rcases lt_or_eq_of_le hm0 with h0 | h0
              · rcases lt_or_eq_of_le hm1 with h1 | h1
                · obtain ⟨z, hz⟩ := hCDFsurj (m / rM M p) (div_pos h0 hrM) (by rw [div_lt_one hrM]; exact h1)
                  have hzm : rM M p * stdNormalCDF z = m := by rw [hz]; field_simp
                  have hcq : p - d - rM M p * stdNormalCDF z = c := by rw [hzm, hcm]
                  refine ⟨z, ?_⟩
                  have hlt := hmono_q d hdpos hdle z
                  rw [hFq z]
                  refine lt_of_le_of_lt ?_ hlt
                  rw [hsplit, hFqdef]; dsimp only
                  rw [hcq]
                  have hc2 : ∫ v, (r v - d) ∂M.posterior c =
                      ∫ v, (if v ≤ M.postMean c + sigmaV M * z then rM M p else 0) ∂M.posterior c := by
                    have e := hcondBB (rM M p) (M.postMean c + sigmaV M * z) c
                    unfold Model.condReward at e
                    rw [e, add_sub_cancel_left, mul_div_cancel_left₀ _ hσv.ne', hzm, hE0]
                  have := (hNP c _ _ hr0m hr0b hc2).1
                  linarith
                · refine ⟨z1, hconstcase (d + rM M p) ?_ (by linarith) (by linarith)⟩
                  have hz : ∫ v, (rM M p - (r v - d)) ∂M.posterior c = 0 := by
                    rw [integral_sub (integrable_const _) hint0, hE0, h1]; simp
                  rw [integral_eq_zero_iff_of_nonneg (f := fun v => rM M p - (r v - d))
                    (fun v => by show (0:ℝ) ≤ rM M p - (r v - d); linarith [hhi v])
                    ((integrable_const _).sub hint0)] at hz
                  filter_upwards [hz] with v hv
                  simp only [Pi.zero_apply] at hv; linarith
              · refine ⟨z1, hconstcase d ?_ (by linarith) (by linarith)⟩
                have hz : ∫ v, (r v - d) ∂M.posterior c = 0 := by rw [hE0, ← h0]
                rw [integral_eq_zero_iff_of_nonneg (fun v => by show (0:ℝ) ≤ r v - d; linarith [hlo v]) hint0] at hz
                filter_upwards [hz] with v hv
                simp only [Pi.zero_apply] at hv; linarith
            have hTend : ∀ (l : Filter ℝ), l.IsCountablyGenerated → ∀ (g : ℝ → ℝ),
                (∀ᵐ v ∂M.prior, Tendsto (fun z => (p - (if v ≤ vZ z then rM M p else 0)) *
                  stdNormalCDF ((v - cZ z) / M.σε)) l (𝓝 (g v))) →
                Tendsto FZ l (𝓝 (∫ v, g v ∂M.prior)) := by
              intro l hl g hg
              have := hl
              rw [show FZ = fun z => ∫ v, (p - (if v ≤ vZ z then rM M p else 0)) *
                stdNormalCDF ((v - cZ z) / M.σε) ∂M.prior from funext hFZint]
              refine tendsto_integral_filter_of_dominated_convergence (fun _ => p) ?_ ?_ (integrable_const p) hg
              · exact Eventually.of_forall fun z => ((measurable_const.sub (Measurable.ite measurableSet_Iic
                  measurable_const measurable_const)).mul (hCDFmeas.comp (by fun_prop))).aestronglyMeasurable
              · refine Eventually.of_forall fun z => Eventually.of_forall fun v => ?_
                have h1 : 0 ≤ p - (if v ≤ vZ z then rM M p else 0) ∧ p - (if v ≤ vZ z then rM M p else 0) ≤ p := by
                  split_ifs <;> constructor <;> linarith only [hrMp, hrM, hp0]
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_pos (hCDFpos _)]
                exact (mul_le_of_le_one_right h1.1 (hCDFle _)).trans h1.2
            have hcZc : Continuous cZ := by rw [hcZ]; exact continuous_const.sub (continuous_const.mul hCDFcont)
            have hvZc : Continuous vZ := by
              rw [hvZ]; unfold Model.postMean
              exact ((continuous_const.mul hcZc).add continuous_const).add (continuous_const.mul continuous_id)
            have hτ0 : 0 ≤ M.tau := by unfold Model.tau; positivity
            have hτ1 : M.tau ≤ 1 := by
              unfold Model.tau; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg M.σε]
            have hcZb : ∀ z, 0 ≤ cZ z ∧ cZ z ≤ p := by
              intro z; rw [hcZ]; dsimp only
              have h1 := hCDFpos z; have h2 := hCDFle z
              have h3 : rM M p * stdNormalCDF z ≤ rM M p := mul_le_of_le_one_right hrM.le h2
              have h4 : 0 ≤ rM M p * stdNormalCDF z := mul_nonneg hrM.le h1.le
              constructor <;> linarith only [h3, h4, hrMp]
            have hvZub : ∀ z, vZ z ≤ p + |M.θ| + sigmaV M * z := by
              intro z; rw [hvZ]; dsimp only; unfold Model.postMean
              have h1 : M.tau * cZ z ≤ p := (mul_le_of_le_one_left (hcZb z).1 hτ1).trans (hcZb z).2
              have h2 : (1 - M.tau) * M.θ ≤ |M.θ| :=
                (mul_le_mul_of_nonneg_left (le_abs_self M.θ) (by linarith only [hτ1])).trans
                  (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hτ0]))
              linarith only [h1, h2]
            have hvZlb : ∀ z, -|M.θ| + sigmaV M * z ≤ vZ z := by
              intro z; rw [hvZ]; dsimp only; unfold Model.postMean
              have h1 : 0 ≤ M.tau * cZ z := mul_nonneg hτ0 (hcZb z).1
              have h2 : -|M.θ| ≤ (1 - M.tau) * M.θ := by
                have h3 : (1 - M.tau) * (-|M.θ|) ≤ (1 - M.tau) * M.θ :=
                  mul_le_mul_of_nonneg_left (neg_abs_le M.θ) (by linarith only [hτ1])
                have h4 : (1 - M.tau) * |M.θ| ≤ |M.θ| := mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hτ0])
                linarith only [h3, h4]
              linarith only [h1, h2]
            have hΦbot : Tendsto stdNormalCDF atBot (𝓝 0) := by
              have := tendsto_cdf_atBot (gaussianReal 0 1)
              convert this using 1; funext x; exact hcdfeq x
            have hΦtop : Tendsto stdNormalCDF atTop (𝓝 1) := by
              have := tendsto_cdf_atTop (gaussianReal 0 1)
              convert this using 1; funext x; exact hcdfeq x
            have hcZbot : Tendsto cZ atBot (𝓝 p) := by
              rw [hcZ]
              have := tendsto_const_nhds (x := p) (f := (atBot : Filter ℝ)) |>.sub (hΦbot.const_mul (rM M p))
              simpa using this
            have hcZtop : Tendsto cZ atTop (𝓝 (p - rM M p)) := by
              rw [hcZ]
              have := tendsto_const_nhds (x := p) (f := (atTop : Filter ℝ)) |>.sub (hΦtop.const_mul (rM M p))
              simpa using this
            have hΦin : ∀ (l : Filter ℝ) (b v : ℝ), Tendsto cZ l (𝓝 b) →
                Tendsto (fun z => stdNormalCDF ((v - cZ z) / M.σε)) l (𝓝 (stdNormalCDF ((v - b) / M.σε))) :=
              fun l b v h => (hCDFcont.tendsto _).comp ((tendsto_const_nhds.sub h).div_const _)
            have hN0 : p * stdNormalCDF ((M.θ - p) / M.σ) = ∫ v, p * stdNormalCDF ((v - p) / M.σε) ∂M.prior := by
              rw [integral_const_mul, hconv]
            have hNtop : ∫ v, (p - rM M p) * stdNormalCDF ((v - (p - rM M p)) / M.σε) ∂M.prior
                ≤ p * stdNormalCDF ((M.θ - p) / M.σ) := by
              rw [integral_const_mul, hconv]; exact hp _ (by linarith only [hrMp])
            have hTbot : Tendsto FZ atBot (𝓝 (p * stdNormalCDF ((M.θ - p) / M.σ))) := by
              rw [hN0]
              refine hTend atBot inferInstance _ (Eventually.of_forall fun v => ?_)
              have hev : ∀ᶠ z in atBot, ¬ (v ≤ vZ z) := by
                filter_upwards [eventually_lt_atBot ((v - p - |M.θ|) / sigmaV M)] with z hz
                have h1 := mul_lt_mul_of_pos_left hz hσv
                rw [mul_div_cancel₀ _ hσv.ne'] at h1
                have h2 := hvZub z
                intro h3; linarith only [h1, h2, h3]
              refine Tendsto.congr' (f₁ := fun z => p * stdNormalCDF ((v - cZ z) / M.σε)) ?_
                ((hΦin _ _ v hcZbot).const_mul p)
              filter_upwards [hev] with z hz
              simp only [hz, if_false, sub_zero]
            have hTtop : Tendsto FZ atTop (𝓝 (∫ v, (p - rM M p) * stdNormalCDF ((v - (p - rM M p)) / M.σε) ∂M.prior)) := by
              refine hTend atTop inferInstance _ (Eventually.of_forall fun v => ?_)
              have hev : ∀ᶠ z in atTop, v ≤ vZ z := by
                filter_upwards [eventually_gt_atTop ((v + |M.θ|) / sigmaV M)] with z hz
                have h1 := mul_lt_mul_of_pos_left hz hσv
                rw [mul_div_cancel₀ _ hσv.ne'] at h1
                have h2 := hvZlb z
                linarith only [h1, h2]
              refine Tendsto.congr' (f₁ := fun z => (p - rM M p) * stdNormalCDF ((v - cZ z) / M.σε)) ?_
                ((hΦin _ _ v hcZtop).const_mul (p - rM M p))
              filter_upwards [hev] with z hz
              simp only [hz, if_true]
            have hFZc : Continuous FZ := by
              rw [continuous_iff_continuousAt]
              intro z0
              have hsing : ∀ᵐ v ∂(volume : Measure ℝ), v ≠ vZ z0 := by
                rw [ae_iff]; simp
              have h := hTend (𝓝 z0) inferInstance (fun v => (p - (if v ≤ vZ z0 then rM M p else 0)) *
                  stdNormalCDF ((v - cZ z0) / M.σε)) ?_
              · rw [← hFZint] at h; exact h
              filter_upwards [hpriorac.ae_le hsing] with v hv
              have hc : Tendsto cZ (𝓝 z0) (𝓝 (cZ z0)) := hcZc.tendsto z0
              rcases lt_or_gt_of_ne hv with hlt | hgt
              · have hev : ∀ᶠ z in 𝓝 z0, v ≤ vZ z :=
                  ((hvZc.tendsto z0).eventually (lt_mem_nhds hlt)).mono fun z hz => hz.le
                refine Tendsto.congr' (f₁ := fun z => (p - rM M p) * stdNormalCDF ((v - cZ z) / M.σε)) ?_ ?_
                · filter_upwards [hev] with z hz
                  simp only [hz, if_true]
                · simp only [hlt.le, if_true]
                  exact (hΦin _ _ v hc).const_mul _
              · have hev : ∀ᶠ z in 𝓝 z0, ¬ (v ≤ vZ z) :=
                  ((hvZc.tendsto z0).eventually (gt_mem_nhds hgt)).mono fun z hz => not_le.mpr hz
                refine Tendsto.congr' (f₁ := fun z => p * stdNormalCDF ((v - cZ z) / M.σε)) ?_ ?_
                · filter_upwards [hev] with z hz
                  simp only [hz, if_false, sub_zero]
                · simp only [not_le.mpr hgt, if_false, sub_zero]
                  exact (hΦin _ _ v hc).const_mul _
            have hFZmax : ∃ zs, ∀ z, FZ z ≤ FZ zs := by
              obtain ⟨z1, hz1⟩ := hkey
              have hbot : ∀ᶠ z in atBot, FZ z < FZ z1 := hTbot.eventually (gt_mem_nhds hz1)
              have htop : ∀ᶠ z in atTop, FZ z < FZ z1 := hTtop.eventually (gt_mem_nhds (lt_of_le_of_lt hNtop hz1))
              obtain ⟨a, ha⟩ := eventually_atBot.1 hbot
              obtain ⟨b, hb⟩ := eventually_atTop.1 htop
              have hmem : z1 ∈ Set.Icc (min a z1) (max b z1) := ⟨min_le_right _ _, le_max_right _ _⟩
              obtain ⟨zs, _, hmax⟩ := (isCompact_Icc (a := min a z1) (b := max b z1)).exists_isMaxOn
                ⟨z1, hmem⟩ hFZc.continuousOn
              refine ⟨zs, fun z => ?_⟩
              have hz1le : FZ z1 ≤ FZ zs := isMaxOn_iff.1 hmax z1 hmem
              by_cases hza : z < min a z1
              · exact (ha z (lt_of_lt_of_le hza (min_le_left _ _)).le).le.trans hz1le
              by_cases hzb : max b z1 < z
              · exact (hb z (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hzb))).le.trans hz1le
              exact isMaxOn_iff.1 hmax z ⟨not_lt.1 hza, not_lt.1 hzb⟩
            refine ⟨?_, ?_⟩
            · obtain ⟨zs, hzs⟩ := hFZmax
              refine ⟨_, cZ zs, ⟨hfeZ' zs, fun r c' hfe => ?_⟩⟩
              suffices hgoal : M.expectedProfit p r c' ≤ FZ zs by
                rw [hFZ] at hgoal; exact hgoal
              obtain ⟨⟨hr, hrb⟩, hspr, hcon⟩ := hfe
              by_cases hv : ∃ v, rM M p < r v
              · obtain ⟨z, hz⟩ := hfloor r c' ⟨⟨hr, hrb⟩, hspr, hcon⟩ hv
                exact hz.le.trans (hzs z)
              push_neg at hv
              have hrb' : ∀ v, r v ∈ Set.Icc 0 (rM M p) := fun v => ⟨(hrb v).1, hv v⟩
              have := hpostprob c'
              have hrint : Integrable r (M.posterior c') :=
                Integrable.of_bound hr.aestronglyMeasurable p (Eventually.of_forall fun v => by
                  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hrb v).1], (hrb v).2⟩)
              have hR0 : 0 ≤ M.condReward r c' := integral_nonneg fun v => (hrb v).1
              have hR1 : M.condReward r c' ≤ rM M p := by
                unfold Model.condReward
                calc ∫ v, r v ∂M.posterior c' ≤ ∫ _v, rM M p ∂M.posterior c' :=
                      integral_mono hrint (integrable_const _) hv
                  _ = rM M p := by simp
              obtain ⟨z1, hz1⟩ := hkey
              have hz1s := hzs z1
              rcases lt_or_eq_of_le hR0 with h0 | h0
              · rcases lt_or_eq_of_le hR1 with h1 | h1
                · obtain ⟨z, hz⟩ := hCDFsurj (M.condReward r c' / rM M p) (div_pos h0 hrM)
                    (by rw [div_lt_one hrM]; exact h1)
                  have e1 : cZ z = c' := by
                    rw [hcZ]; dsimp only; rw [hz]
                    have : rM M p * (M.condReward r c' / rM M p) = M.condReward r c' := by field_simp
                    linarith
                  have hfz := hfeZ' z
                  rw [e1] at hfz
                  have hc2 : ∫ v, r v ∂M.posterior c' = ∫ v, (if v ≤ vZ z then rM M p else 0) ∂M.posterior c' := by
                    have h2 := hfz.2.2; unfold Model.condReward at h2 hcon; linarith
                  have hNP1 := (hNP c' (vZ z) r hr hrb' hc2).1
                  have hF : FZ z = M.expectedProfit p (fun v => if v ≤ vZ z then rM M p else 0) c' := by
                    rw [hFZ]; dsimp only; rw [e1]
                  rw [hprofit _ _ hr hrb]
                  rw [hprofit _ _ hfz.1.1 hfz.1.2] at hF
                  linarith [hzs z]
                · have hz : ∫ v, (rM M p - r v) ∂M.posterior c' = 0 := by
                    rw [integral_sub (integrable_const _) hrint]
                    unfold Model.condReward at h1; simp; linarith
                  have hint2 : Integrable (fun v => rM M p - r v) (M.posterior c') :=
                    (integrable_const _).sub hrint
                  rw [integral_eq_zero_iff_of_nonneg (f := fun v => rM M p - r v)
                    (fun v => by show (0:ℝ) ≤ rM M p - r v; linarith [hv v]) hint2] at hz
                  have hz' : r =ᵐ[M.posterior c'] fun _ => rM M p := by
                    filter_upwards [hz] with v hv
                    simp only [Pi.zero_apply] at hv; linarith
                  have h1' := hconstProfit r c' (rM M p) hr hrb hz'
                  have h2 := hp c' (by linarith)
                  rw [show p - rM M p = c' by linarith] at h1'
                  linarith
              · have hz : ∫ v, r v ∂M.posterior c' = 0 := by unfold Model.condReward at h0; linarith
                rw [integral_eq_zero_iff_of_nonneg (fun v => (hrb v).1) hrint] at hz
                have := hconstProfit r c' 0 hr hrb hz
                have hc0 : c' = p := by linarith
                have e : stdNormalCDF ((M.θ - c') / M.σ) = stdNormalCDF ((M.θ - p) / M.σ) := by rw [hc0]
                rw [sub_zero, e] at this
                linarith
            · intro rhat c hopt
              have hmeas := hopt.1.1.1
              have hrb := hopt.1.1.2
              have hcon := hopt.1.2.2
              have hrint : Integrable rhat (M.posterior c) := by
                have := hpostprob c
                exact Integrable.of_bound hmeas.aestronglyMeasurable p (Eventually.of_forall fun v => by
                  rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [(hrb v).1], (hrb v).2⟩)
              obtain ⟨z1, hlt'⟩ := hkey
              have hbest := hopt.2 _ _ (hfeZ' z1)
              rw [hFZ] at hlt'
              dsimp only at hlt'
              -- (a) the optimal reward never exceeds `rM` (floor of an optimal reward is zero)
              have hle : ∀ v, rhat v ≤ rM M p := by
                by_cases hpB : p ≤ spreadBound M
                · have : rM M p = p := min_eq_left hpB
                  intro v; rw [this]; exact (hrb v).2
                · intro v; by_contra hcon'; push_neg at hcon'
                  obtain ⟨z, hz⟩ := hfloor rhat c hopt.1 ⟨v, hcon'⟩
                  have := hopt.2 _ _ (hfeZ' z)
                  rw [hFZ] at hz; dsimp only at hz; linarith
              -- (b) the optimal cutoff is strictly inside `(p - rM, p)` (a rebate is strictly profitable)
              have hcp : c < p := by
                have hR0 : 0 ≤ M.condReward rhat c := integral_nonneg fun v => (hrb v).1
                rcases lt_or_eq_of_le (show c ≤ p by linarith) with h | h
                · exact h
                · exfalso
                  have hz : ∫ v, rhat v ∂M.posterior c = 0 := by unfold Model.condReward at hcon; linarith
                  rw [integral_eq_zero_iff_of_nonneg (fun v => (hrb v).1) hrint] at hz
                  have := hconstProfit rhat c 0 hmeas hrb hz
                  rw [h, sub_zero] at this
                  rw [h] at hbest
                  linarith
              have hcl : p - rM M p < c := by
                have := hpostprob c
                have hR : M.condReward rhat c ≤ rM M p := by
                  unfold Model.condReward
                  calc ∫ v, rhat v ∂M.posterior c ≤ ∫ _v, rM M p ∂M.posterior c :=
                        integral_mono hrint (integrable_const _) hle
                    _ = rM M p := by simp
                rcases lt_or_eq_of_le (show p - rM M p ≤ c by linarith) with h | h
                · exact h
                · exfalso
                  have hz : ∫ v, (rM M p - rhat v) ∂M.posterior c = 0 := by
                    rw [integral_sub (integrable_const _) hrint]
                    unfold Model.condReward at hcon; simp; linarith
                  have hint2 : Integrable (fun v => rM M p - rhat v) (M.posterior c) :=
                    (integrable_const _).sub hrint
                  rw [integral_eq_zero_iff_of_nonneg (f := fun v => rM M p - rhat v)
                    (fun v => by show (0:ℝ) ≤ rM M p - rhat v; linarith [hle v]) hint2] at hz
                  have hz' : rhat =ᵐ[M.posterior c] fun _ => rM M p := by
                    filter_upwards [hz] with v hv
                    simp only [Pi.zero_apply] at hv; linarith
                  have h1 := hconstProfit rhat c (rM M p) hmeas hrb hz'
                  have hc0 : 0 ≤ c := by have := min_le_left p (spreadBound M); unfold rM at h; linarith
                  have h2 := hp c hc0
                  have : p - rM M p = c := by linarith
                  rw [this] at h1
                  linarith
              obtain ⟨vc, hae, hpc⟩ := hstruct rhat c hopt hle hcp hcl
              refine ⟨vc, hae, hpc, ?_⟩
              -- (c) first-order condition in `c` along the threshold family
              obtain ⟨z0, hz0⟩ : ∃ z0 : ℝ, z0 = (vc - M.postMean c) / sigmaV M := ⟨_, rfl⟩
              rw [← hz0] at hpc ⊢
              obtain ⟨pdf, hpdf⟩ : ∃ pdf : ℝ → ℝ, pdf = gaussianPDFReal M.θ (M.σθ ^ 2).toNNReal := ⟨_, rfl⟩
              obtain ⟨cz, hcz⟩ : ∃ cz : ℝ → ℝ, cz = fun z => p - rM M p * stdNormalCDF z := ⟨_, rfl⟩
              obtain ⟨vz, hvz⟩ : ∃ vz : ℝ → ℝ, vz = fun z => M.postMean (cz z) + sigmaV M * z := ⟨_, rfl⟩
              have hcz0 : cz z0 = c := by rw [hcz]; dsimp only; linarith
              have hvz0 : vz z0 = vc := by rw [hvz]; dsimp only; rw [hcz0, hz0]; field_simp; ring
              have hzv : ∀ z, (vz z - M.postMean (cz z)) / sigmaV M = z := by
                intro z; rw [hvz]; dsimp only; field_simp; ring
              have hfeZ : ∀ z, FeasibleSC M p (fun v => if v ≤ vz z then rM M p else 0) (cz z) := by
                intro z; apply hthrFeas; rw [hzv, hcz]; dsimp only; ring
              have hpdfnn : ∀ v, 0 ≤ pdf v := by intro v; rw [hpdf]; exact gaussianPDFReal_nonneg _ _ _
              have hpdfint : Integrable pdf := by rw [hpdf]; exact integrable_gaussianPDFReal _ _
              have hpdfcont : Continuous pdf := by
                rw [hpdf]; unfold gaussianPDFReal; fun_prop
              have hprior_set : ∀ (a : ℝ) (g : ℝ → ℝ), ∫ v, (if v ≤ a then (1:ℝ) else 0) * g v ∂M.prior
                  = ∫ v in Set.Iic a, g v * pdf v := by
                intro a g
                unfold Model.prior
                rw [integral_gaussianReal_eq_integral_smul hθ2ne, ← integral_indicator measurableSet_Iic]
                congr 1; funext v
                by_cases hv : v ≤ a
                · simp [hv, hpdf]; ring
                · simp [hv]
              obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ → ℝ,
                  G = fun a b => ∫ v in Set.Iic a, stdNormalCDF ((v - b) / M.σε) * pdf v := ⟨_, rfl⟩
              have hthrcost : ∀ a b, ∫ v, (if v ≤ a then rM M p else 0) * stdNormalCDF ((v - b) / M.σε) ∂M.prior
                  = rM M p * G a b := by
                intro a b
                rw [hG]; dsimp only
                rw [← hprior_set a (fun v => stdNormalCDF ((v - b) / M.σε)), ← integral_const_mul]
                congr 1; funext v
                by_cases hv : v ≤ a <;> simp [hv]
              obtain ⟨Ft, hFt⟩ : ∃ Ft : ℝ → ℝ,
                  Ft = fun z => p * stdNormalCDF ((M.θ - cz z) / M.σ) - rM M p * G (vz z) (cz z) := ⟨_, rfl⟩
              have hval : ∀ z, M.expectedProfit p (fun v => if v ≤ vz z then rM M p else 0) (cz z) = Ft z := by
                intro z
                rw [hprofit _ _ (hfeZ z).1.1 (hfeZ z).1.2, hconv, hthrcost, hFt]
              have hopt0 : M.expectedProfit p rhat c = Ft z0 := by
                rw [← hval z0, hcz0, hvz0]
                have hfeC := hthrFeas c vc (by rw [← hz0]; exact hpc)
                rw [hprofit _ _ hmeas hrb, hprofit _ _ hfeC.1.1 hfeC.1.2]
                congr 1
                apply integral_congr_ae
                filter_upwards [hpriorac.ae_le hae] with v hv
                rw [hv]
              have hFtle : ∀ z, Ft z ≤ Ft z0 := by
                intro z
                rw [← hopt0, ← hval z]
                exact hopt.2 _ _ (hfeZ z)
              have hΦderiv : ∀ x, HasDerivAt stdNormalCDF (stdNormalPDF x) x := by
                intro x
                have hg := hgI
                have e := hΦe
                rw [e]
                have := (((Continuous.integral_hasStrictDerivAt (f := fun z : ℝ => Real.exp (-z ^ 2 / 2))
                  (by fun_prop) 0 x).hasDerivAt).const_add
                    (∫ z in Set.Iic (0:ℝ), Real.exp (-z ^ 2 / 2))).const_mul (1 / Real.sqrt (2 * Real.pi))
                unfold stdNormalPDF
                exact this
              have hΦlip : ∀ x y, |stdNormalCDF x - stdNormalCDF y| ≤ |x - y| := by
                intro x y
                have := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
                  (f := stdNormalCDF) (f' := stdNormalPDF) (C := 1)
                  (fun x _ => (hΦderiv x).hasDerivWithinAt)
                  (fun x _ => by rw [Real.norm_eq_abs, abs_of_pos (hPDFpos x)]; exact hPDFle x)
                  (Set.mem_univ y) (Set.mem_univ x)
                simpa [Real.norm_eq_abs] using this
              have hczd : ∀ z, HasDerivAt cz (-(rM M p * stdNormalPDF z)) z := by
                intro z; rw [hcz]
                have := ((hΦderiv z).const_mul (rM M p)).const_sub p
                convert this using 1
              have hvzd : HasDerivAt vz (M.tau * (-(rM M p * stdNormalPDF z0)) + sigmaV M) z0 := by
                rw [hvz]
                unfold Model.postMean
                have := (((hczd z0).const_mul M.tau).add_const ((1 - M.tau) * M.θ)).add
                  ((hasDerivAt_id' z0).const_mul (sigmaV M))
                exact this.congr_deriv (by ring)
              have hPDFmeas : Measurable stdNormalPDF := by unfold stdNormalPDF; fun_prop
              obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
                  A = fun z => ∫ v in Set.Iic vc, stdNormalCDF ((v - cz z) / M.σε) * pdf v := ⟨_, rfl⟩
              have hAd : HasDerivAt A (∫ v in Set.Iic vc, stdNormalPDF ((v - cz z0) / M.σε) *
                  (rM M p * stdNormalPDF z0 / M.σε) * pdf v) z0 := by
                rw [hA]
                have hkmz : ∀ z, Measurable (fun v : ℝ => stdNormalCDF ((v - cz z) / M.σε) * pdf v) := fun z =>
                  (hCDFmeas.comp (by fun_prop)).mul hpdfcont.measurable
                refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun v => rM M p / M.σε * pdf v)
                  (F' := fun z v => stdNormalPDF ((v - cz z) / M.σε) * (rM M p * stdNormalPDF z / M.σε) * pdf v)
                  (s := Set.univ) Filter.univ_mem (Eventually.of_forall fun z => (hkmz z).aestronglyMeasurable)
                  ?_ ?_ ?_ ?_ ?_).2
                · refine Integrable.mono' (hpdfint.integrableOn) (hkmz z0).aestronglyMeasurable
                    (Eventually.of_forall fun v => ?_)
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdfnn v)]
                  exact mul_le_of_le_one_left (hpdfnn v)
                    (abs_le.mpr ⟨by linarith [hCDFpos ((v - cz z0) / M.σε)], hCDFle _⟩)
                · exact (((hPDFmeas.comp (by fun_prop)).mul_const _).mul hpdfcont.measurable).aestronglyMeasurable
                · refine Eventually.of_forall fun v z _ => ?_
                  have h5 : 0 ≤ rM M p * stdNormalPDF z / M.σε := by have := hPDFpos z; positivity
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hpdfnn v), abs_of_pos (hPDFpos _),
                    abs_of_nonneg h5]
                  have h1 := hPDFle ((v - cz z) / M.σε)
                  have h3 : rM M p * stdNormalPDF z / M.σε ≤ rM M p / M.σε := by
                    apply div_le_div_of_nonneg_right _ hε.le
                    exact mul_le_of_le_one_right hrM.le (hPDFle z)
                  have h4 : stdNormalPDF ((v - cz z) / M.σε) * (rM M p * stdNormalPDF z / M.σε) ≤ rM M p / M.σε := by
                    exact (mul_le_of_le_one_left h5 h1).trans h3
                  exact mul_le_mul_of_nonneg_right h4 (hpdfnn v)
                · exact (hpdfint.const_mul _).integrableOn
                · refine Eventually.of_forall fun v z _ => ?_
                  have h1 : HasDerivAt (fun z => (v - cz z) / M.σε) (rM M p * stdNormalPDF z / M.σε) z := by
                    have := ((hczd z).const_sub v).div_const M.σε
                    exact this.congr_deriv (by ring)
                  exact ((hΦderiv ((v - cz z) / M.σε)).comp z h1).mul_const (pdf v)
              have hf1cont : Continuous (fun v => stdNormalCDF ((v - c) / M.σε) * pdf v) :=
                (hCDFcont.comp (by fun_prop)).mul hpdfcont
              obtain ⟨B1, hB1⟩ : ∃ B1 : ℝ → ℝ,
                  B1 = fun z => ∫ v in vc..vz z, stdNormalCDF ((v - c) / M.σε) * pdf v := ⟨_, rfl⟩
              have hB1d : HasDerivAt B1 (stdNormalCDF ((vc - c) / M.σε) * pdf vc *
                  (M.tau * (-(rM M p * stdNormalPDF z0)) + sigmaV M)) z0 := by
                rw [hB1]
                have h1 := (hf1cont.integral_hasStrictDerivAt vc (vz z0)).hasDerivAt
                have := h1.comp z0 hvzd
                rw [hvz0] at this
                exact this
              obtain ⟨Pm, hPm⟩ : ∃ Pm : ℝ, Pm = (Real.sqrt (2 * Real.pi * (M.σθ ^ 2).toNNReal))⁻¹ := ⟨_, rfl⟩
              have hpdfle : ∀ v, pdf v ≤ Pm := by
                intro v; rw [hpdf, hPm, gaussianPDFReal_def]
                have : Real.exp (-(v - M.θ) ^ 2 / (2 * ((M.σθ ^ 2).toNNReal : ℝ))) ≤ 1 := by
                  apply Real.exp_le_one_iff.mpr
                  apply div_nonpos_of_nonpos_of_nonneg
                  · have := sq_nonneg (v - M.θ); linarith
                  · positivity
                have h0 : 0 ≤ (Real.sqrt (2 * Real.pi * (M.σθ ^ 2).toNNReal))⁻¹ := by positivity
                calc _ ≤ (Real.sqrt (2 * Real.pi * (M.σθ ^ 2).toNNReal))⁻¹ * 1 := mul_le_mul_of_nonneg_left this h0
                  _ = _ := mul_one _
              have hPm0 : 0 ≤ Pm := (hpdfnn 0).trans (hpdfle 0)
              obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (M.tau * rM M p + sigmaV M) * (rM M p / M.σε * Pm) := ⟨_, rfl⟩
              have hτ0 : 0 ≤ M.tau := by unfold Model.tau; positivity
              have hfi : ∀ b, Integrable (fun v => stdNormalCDF ((v - b) / M.σε) * pdf v) := by
                intro b
                refine Integrable.mono' hpdfint
                  ((hCDFmeas.comp (by fun_prop)).mul hpdfcont.measurable).aestronglyMeasurable
                  (Eventually.of_forall fun v => ?_)
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdfnn v)]
                exact mul_le_of_le_one_left (hpdfnn v)
                  (abs_le.mpr ⟨by linarith [hCDFpos ((v - b) / M.σε)], hCDFle _⟩)
              have hsplitA : ∀ z, G (vz z) (cz z) = A z + ∫ v in vc..vz z, stdNormalCDF ((v - cz z) / M.σε) * pdf v := by
                intro z
                rw [hG, hA]; dsimp only
                rw [← intervalIntegral.integral_Iic_sub_Iic (hfi _).integrableOn (hfi _).integrableOn]; ring
              have hsplit2A : ∀ z, ∫ v in vc..vz z, stdNormalCDF ((v - cz z) / M.σε) * pdf v
                    = B1 z + ∫ v in vc..vz z, (stdNormalCDF ((v - cz z) / M.σε) - stdNormalCDF ((v - c) / M.σε)) * pdf v := by
                intro z
                rw [hB1]; dsimp only
                have e : (fun v => (stdNormalCDF ((v - cz z) / M.σε) - stdNormalCDF ((v - c) / M.σε)) * pdf v)
                    = fun v => stdNormalCDF ((v - cz z) / M.σε) * pdf v - stdNormalCDF ((v - c) / M.σε) * pdf v := by
                  funext v; ring
                rw [e, intervalIntegral.integral_sub (hfi _).intervalIntegrable (hfi _).intervalIntegrable]; ring
              have hbdA : ∀ z, ∫ v in vc..vz z, (stdNormalCDF ((v - cz z) / M.σε) - stdNormalCDF ((v - c) / M.σε)) * pdf v
                    ≤ (|cz z - c| / M.σε * Pm) * |vz z - vc| := by
                intro z
                refine le_trans (le_abs_self _) ?_
                rw [← Real.norm_eq_abs]
                apply intervalIntegral.norm_integral_le_of_norm_le_const
                intro v _
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpdfnn v)]
                refine mul_le_mul ?_ (hpdfle v) (hpdfnn v) (div_nonneg (abs_nonneg _) hε.le)
                refine (hΦlip _ _).trans (le_of_eq ?_)
                rw [← sub_div, abs_div, abs_of_pos hε]; congr 1; rw [abs_sub_comm]; congr 1; ring
              have hcdA : ∀ z, |cz z - c| ≤ rM M p * |z - z0| := by
                intro z
                rw [← hcz0, hcz]; dsimp only
                rw [show p - rM M p * stdNormalCDF z - (p - rM M p * stdNormalCDF z0)
                    = rM M p * (stdNormalCDF z0 - stdNormalCDF z) by ring,
                  abs_mul, abs_of_pos hrM, abs_sub_comm z z0]
                exact mul_le_mul_of_nonneg_left (hΦlip _ _) hrM.le
              have hvdA : ∀ z, |vz z - vc| ≤ (M.tau * rM M p + sigmaV M) * |z - z0| := by
                intro z
                rw [← hvz0, hvz]; dsimp only; unfold Model.postMean
                rw [show M.tau * cz z + (1 - M.tau) * M.θ + sigmaV M * z
                    - (M.tau * cz z0 + (1 - M.tau) * M.θ + sigmaV M * z0)
                    = M.tau * (cz z - cz z0) + sigmaV M * (z - z0) by ring]
                refine (abs_add_le _ _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg hτ0, abs_of_pos hσv, hcz0]
                have := mul_le_mul_of_nonneg_left (hcdA z) hτ0
                linarith only [this]
              have hX : ∀ z, G (vz z) (cz z) ≤ A z + B1 z + K * (z - z0) ^ 2 := by
                intro z
                have hsplit := hsplitA z
                have hsplit2 := hsplit2A z
                have hbd := hbdA z
                have hcd := hcdA z
                have hvd := hvdA z
                have hsq : |z - z0| * |z - z0| = (z - z0) ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
                rw [hsplit, hsplit2]
                have : (|cz z - c| / M.σε * Pm) * |vz z - vc| ≤ K * (z - z0) ^ 2 := by
                  rw [hK, ← hsq]
                  have h1 : |cz z - c| / M.σε * Pm ≤ rM M p * |z - z0| / M.σε * Pm := by
                    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcd hε.le) hPm0
                  calc (|cz z - c| / M.σε * Pm) * |vz z - vc|
                      ≤ (rM M p * |z - z0| / M.σε * Pm) * ((M.tau * rM M p + sigmaV M) * |z - z0|) :=
                        mul_le_mul h1 hvd (abs_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg hrM.le (abs_nonneg _)) hε.le) hPm0)
                    _ = _ := by ring
                linarith only [hbd, this]
              obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun z => p * stdNormalCDF ((M.θ - cz z) / M.σ)
                  - rM M p * (A z + B1 z + K * (z - z0) ^ 2) := ⟨_, rfl⟩
              have hPle : ∀ z, P z ≤ P z0 := by
                intro z
                have h1 : P z ≤ Ft z := by
                  rw [hP, hFt]; dsimp only
                  have := mul_le_mul_of_nonneg_left (hX z) hrM.le
                  linarith only [this]
                have h2 : P z0 = Ft z0 := by
                  rw [hP, hFt]; dsimp only
                  have hs : G (vz z0) (cz z0) = A z0 := by rw [hG, hA, hvz0]
                  have hB0 : B1 z0 = 0 := by rw [hB1]; dsimp only; rw [hvz0, intervalIntegral.integral_same]
                  rw [hs, hB0]; ring
                linarith only [h1, h2, hFtle z]
              have hPd : HasDerivAt P (p * (stdNormalPDF ((M.θ - c) / M.σ) * (rM M p * stdNormalPDF z0 / M.σ))
                  - rM M p * ((∫ v in Set.Iic vc, stdNormalPDF ((v - cz z0) / M.σε) *
                      (rM M p * stdNormalPDF z0 / M.σε) * pdf v)
                    + stdNormalCDF ((vc - c) / M.σε) * pdf vc * (M.tau * (-(rM M p * stdNormalPDF z0)) + sigmaV M)
                    + K * (2 * (z0 - z0)))) z0 := by
                rw [hP]
                have h1 : HasDerivAt (fun z => (M.θ - cz z) / M.σ) (rM M p * stdNormalPDF z0 / M.σ) z0 := by
                  have := ((hczd z0).const_sub M.θ).div_const M.σ
                  exact this.congr_deriv (by ring)
                have h2 := ((hΦderiv _).comp z0 h1).const_mul p
                rw [hcz0] at h2
                have h3 : HasDerivAt (fun z => K * (z - z0) ^ 2) (K * (2 * (z0 - z0))) z0 := by
                  have := (((hasDerivAt_id' z0).sub_const z0).pow 2).const_mul K
                  exact this.congr_deriv (by ring)
                exact h2.sub (((hAd.add hB1d).add h3).const_mul (rM M p))
              have hD := (IsMaxOn.isLocalMax (s := Set.univ) (isMaxOn_iff.mpr fun z _ => hPle z)
                Filter.univ_mem).hasDerivAt_eq_zero hPd
              have hI : ∫ v in Set.Iic vc, stdNormalPDF ((v - cz z0) / M.σε) * (rM M p * stdNormalPDF z0 / M.σε) * pdf v
                  = rM M p * stdNormalPDF z0 * (M.psi c * stdNormalCDF z0) := by
                have h1 := hprior_set vc (fun v => stdNormalPDF ((v - c) / M.σε) / M.σε)
                have h2 := hbayesI c (fun v => if v ≤ vc then (1:ℝ) else 0)
                have h3 := hcondBB 1 vc c
                unfold Model.condReward at h3
                beta_reduce at h1 h2 h3
                have e : (fun v => stdNormalPDF ((v - cz z0) / M.σε) * (rM M p * stdNormalPDF z0 / M.σε) * pdf v)
                    = fun v => (rM M p * stdNormalPDF z0) * (stdNormalPDF ((v - c) / M.σε) / M.σε * pdf v) := by
                  funext v; rw [hcz0]; ring
                rw [e, integral_const_mul, ← h1, h2, h3, ← hz0, one_mul]
              have hpost : gaussianPDFReal (M.postMean c) M.σv2.toNNReal vc = stdNormalPDF z0 / sigmaV M := by
                rw [gaussianPDFReal_def, Real.coe_toNNReal _ (by rw [hσv2]; positivity), hσv2, hz0]
                unfold stdNormalPDF
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσv.le]
                have e : -(vc - M.postMean c) ^ 2 / (2 * sigmaV M ^ 2) = -((vc - M.postMean c) / sigmaV M) ^ 2 / 2 := by
                  field_simp
                beta_reduce; rw [e]; field_simp
              have hbv := hbayes c vc
              rw [hφsymm, ← hpdf, hpost] at hbv
              rw [hI] at hD
              have hc0 : 0 < c := by have : rM M p ≤ p := min_le_left _ _; linarith only [this, hcl]
              have hψ0 : 0 < M.psi c := by unfold Model.psi; exact div_pos (hPDFpos _) hσ
              have hψd : M.psi c = stdNormalPDF ((M.θ - c) / M.σ) / M.σ := rfl
              have hQ0 := hPDFpos z0
              have hY := hPDFpos ((vc - c) / M.σε)
              generalize stdNormalCDF ((vc - c) / M.σε) = X at hD ⊢
              generalize stdNormalPDF ((vc - c) / M.σε) = Y at hbv hY ⊢
              generalize stdNormalPDF z0 = Q0 at hD hbv hQ0 ⊢
              generalize stdNormalCDF z0 = S at hD hpc
              generalize pdf vc = d at hD hbv
              generalize stdNormalPDF ((M.θ - c) / M.σ) = U at hD hψd
              generalize M.psi c = ψ at hD hψd hbv hψ0
              clear * - hD hpc hbv hψd hψ0 hQ0 hY hc0 hrM hε hσ hσv
              have hinner : p * (U * (Q0 / M.σ)) - (rM M p * Q0 * (ψ * S) + X * d * (M.tau * (-(rM M p * Q0)) + sigmaV M)) = 0 := by
                have h := hD
                rw [show z0 - z0 = 0 by ring, mul_zero, mul_zero, add_zero] at h
                have h' : rM M p * (p * (U * (Q0 / M.σ)) - (rM M p * Q0 * (ψ * S) + X * d * (M.tau * (-(rM M p * Q0)) + sigmaV M))) = 0 := by
                  rw [← h]; ring
                rcases mul_eq_zero.mp h' with h0 | h0
                · exact absurd h0 hrM.ne'
                · exact h0
              have hUψ : U = ψ * M.σ := by rw [hψd]; field_simp
              have key : c * ψ * Q0 = X * d * (sigmaV M - M.tau * rM M p * Q0) := by
                rw [hUψ] at hinner
                have e : p * (ψ * M.σ * (Q0 / M.σ)) = p * ψ * Q0 := by field_simp
                rw [e] at hinner
                linear_combination hinner - ψ * Q0 * hpc
              have hd : d = ψ * Q0 * M.σε / (sigmaV M * Y) := by
                field_simp; field_simp at hbv; linear_combination hbv
              rw [hd] at key
              have hW : X / (Y / M.σε) * (1 - M.tau * rM M p * (Q0 / sigmaV M)) = c := by
                have hne : ψ * Q0 ≠ 0 := by positivity
                apply mul_left_cancel₀ hne
                rw [← sub_eq_zero]
                have : ψ * Q0 * (X / (Y / M.σε) * (1 - M.tau * rM M p * (Q0 / sigmaV M))) - ψ * Q0 * c
                    = X * (ψ * Q0 * M.σε / (sigmaV M * Y)) * (sigmaV M - M.tau * rM M p * Q0) - c * ψ * Q0 := by
                  field_simp
                rw [this, key, sub_self]
              have hQf : 1 - M.tau * rM M p * (Q0 / sigmaV M) ≠ 0 := by
                intro h0; rw [h0, mul_zero] at hW; linarith only [hW, hc0]
              rw [eq_div_iff hQf]; exact hW)
