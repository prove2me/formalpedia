-- Prove2me | solution 1 for MaxSpectralRisk.Duality.Supplement.proposition_9
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:18:30.588208+00:00
-- url     : https://prove2.me/submissions/aac47f88-b1f0-47c8-8725-a8c5ef94d555

import Mathlib
import Definitions.hex_ac.hex_dd.Def_MaxSpectralRisk_Duality_Supplement_Correspondence
import Definitions.hex_ac.hex_7d.Def_MaxSpectralRisk_Duality_Supplement_Envelope

open MaxSpectralRisk
open MaxSpectralRisk.Duality
open MaxSpectralRisk.Duality.Supplement

open MeasureTheory Filter Topology

/-- Proposition 9, p. 17: open-set lower hemicontinuity. -/
theorem solution {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    IsLHC (Galpha (W := W) α) := by
      intro π O hO hne
      obtain ⟨Θ, hΘG, hΘO⟩ := hne
      have hW : Nonempty W := nonempty_of_isProbabilityMeasure (π : Measure W)
      set cR : ℝ := (1 - α)⁻¹ with hcR_def
      have hc1 : 1 < cR := by
        rw [hcR_def]; exact one_lt_inv_iff₀.mpr ⟨by linarith, by linarith⟩
      have hΘle : (Θ : Measure W) ≤ ENNReal.ofReal cR • (π : Measure W) := hΘG
      have hac : (Θ : Measure W) ≪ (π : Measure W) := Measure.absolutelyContinuous_of_le_smul hΘle
      set f : W → ℝ := fun x => ((Θ : Measure W).rnDeriv π x).toReal with hf_def
      have hf_int : Integrable f (π : Measure W) := Measure.integrable_toReal_rnDeriv
      have hrn_le : (Θ : Measure W).rnDeriv π ≤ᵐ[(π : Measure W)] fun _ => ENNReal.ofReal cR := by
        refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
        intro s hs _
        rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
        have := hΘle s
        simpa [Measure.smul_apply, smul_eq_mul, mul_comm] using this
      have hf_bd : ∀ᵐ x ∂(π : Measure W), 0 ≤ f x ∧ f x ≤ cR := by
        filter_upwards [hrn_le] with x hx
        refine ⟨ENNReal.toReal_nonneg, ?_⟩
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
        rwa [ENNReal.toReal_ofReal (by linarith)] at this
      have hf_one : ∫ x, f x ∂(π : Measure W) = 1 := by
        rw [hf_def, Measure.integral_toReal_rnDeriv hac]; simp
      have hf_smul : ∀ φ : W → ℝ, ∫ x, f x * φ x ∂(π : Measure W) = ∫ x, φ x ∂(Θ : Measure W) := by
        intro φ
        rw [← integral_rnDeriv_smul hac]; rfl
      -- approximation
      have key : ∀ ε : ℝ, 0 < ε → ∃ k : BoundedContinuousFunction W ℝ, ∃ B : ℝ,
          (∀ x, 0 ≤ k x) ∧ (∀ x, k x ≤ B) ∧ B < cR * ∫ x, k x ∂(π : Measure W) ∧
          ∫ x, |k x - f x| ∂(π : Measure W) ≤ ε := by
        intro ε hε
        have := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure (π : Measure W)
        set s : ℝ := min (1/2) (ε / (2 * (1 + cR))) with hs_def
        have hs0 : 0 < s := lt_min (by norm_num) (div_pos hε (by linarith))
        have hs1 : s ≤ 1/2 := min_le_left _ _
        have hs2 : s ≤ ε / (2 * (1 + cR)) := min_le_right _ _
        have hs2' : s * (2 * (1 + cR)) ≤ ε := (le_div_iff₀ (by linarith)).mp hs2
        set δ : ℝ := min (ε/2) (s * (cR - 1) / (2 * cR)) with hδ_def
        have hδ0 : 0 < δ := lt_min (by linarith) (div_pos (mul_pos hs0 (by linarith)) (by linarith))
        have hδ1 : δ ≤ ε/2 := min_le_left _ _
        have hδ2 : δ ≤ s * (cR - 1) / (2 * cR) := min_le_right _ _
        have hδ2' : δ * (2 * cR) ≤ s * (cR - 1) := (le_div_iff₀ (by linarith)).mp hδ2
        obtain ⟨g, hg, hgint⟩ := hf_int.exists_boundedContinuous_integral_sub_le hδ0
        have hgf : ∫ x, |g x - f x| ∂(π : Measure W) ≤ δ := by
          calc _ = ∫ x, ‖f x - g x‖ ∂(π : Measure W) := by
                  congr 1; ext x; rw [Real.norm_eq_abs, abs_sub_comm]
            _ ≤ δ := hg
        have hgfi : Integrable (fun x => |g x - f x|) (π : Measure W) := (hgint.sub hf_int).abs
        set y : BoundedContinuousFunction W ℝ := (g ⊓ BoundedContinuousFunction.const W cR) ⊔ 0
          with hy_def
        have hy : ∀ x, y x = max (min (g x) cR) 0 := fun x => by simp [hy_def]
        set kk : BoundedContinuousFunction W ℝ := (1 - s) • y + BoundedContinuousFunction.const W s
          with hkk_def
        have hkk : ∀ x, kk x = (1 - s) * max (min (g x) cR) 0 + s := fun x => by
          simp [hkk_def, hy]
        refine ⟨kk, (1 - s) * cR + s, ?_, ?_, ?_, ?_⟩
        · intro x; rw [hkk]; have := le_max_right (min (g x) cR) 0; nlinarith
        · intro x; rw [hkk]
          have : max (min (g x) cR) 0 ≤ cR := max_le (min_le_right _ _) (by linarith)
          nlinarith
        · have hlow : ∀ᵐ x ∂(π : Measure W), (1 - s) * (f x - |g x - f x|) + s ≤ kk x := by
            filter_upwards [hf_bd] with x hx
            rw [hkk]
            have : f x - |g x - f x| ≤ max (min (g x) cR) 0 := by
              have := neg_abs_le (g x - f x); have := le_abs_self (g x - f x)
              simp only [max_def, min_def]; split_ifs <;> linarith [hx.1, hx.2]
            nlinarith
          have hint1 : Integrable (fun x => (1 - s) * (f x - |g x - f x|) + s) (π : Measure W) :=
            ((hf_int.sub hgfi).const_mul _).add (integrable_const _)
          have hmono := integral_mono_ae hint1 (kk.integrable _) hlow
          have hA : Integrable (fun x => (1 - s) * (f x - |g x - f x|)) (π : Measure W) :=
            (hf_int.sub hgfi).const_mul _
          rw [integral_add hA (integrable_const _), integral_const_mul,
            integral_sub hf_int hgfi, hf_one, integral_const] at hmono
          simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
          have h1s : 0 ≤ 1 - s := by linarith
          have hI : (1 - s) * (1 - δ) + s ≤ ∫ x, kk x ∂(π : Measure W) := by
            nlinarith [mul_le_mul_of_nonneg_left hgf h1s]
          have hI2 := mul_le_mul_of_nonneg_left hI (by linarith : (0:ℝ) ≤ cR)
          have hp : 0 < s * cR * δ := mul_pos (mul_pos hs0 (by linarith)) hδ0
          nlinarith
        · have hpt : ∀ᵐ x ∂(π : Measure W), |kk x - f x| ≤ |g x - f x| + s * (1 + cR) := by
            filter_upwards [hf_bd] with x hx
            rw [hkk]
            have hyb : |max (min (g x) cR) 0 - f x| ≤ |g x - f x| := by
              have := neg_abs_le (g x - f x); have := le_abs_self (g x - f x)
              rw [abs_le]; constructor <;> (simp only [max_def, min_def]; split_ifs <;> linarith [hx.1, hx.2])
            have h1f : |1 - f x| ≤ 1 + cR := by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
            have e : (1 - s) * max (min (g x) cR) 0 + s - f x
                = (1 - s) * (max (min (g x) cR) 0 - f x) + s * (1 - f x) := by ring
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos (by linarith : (0:ℝ) < 1 - s), abs_of_pos hs0]
            nlinarith [abs_nonneg (max (min (g x) cR) 0 - f x), abs_nonneg (g x - f x)]
          calc ∫ x, |kk x - f x| ∂(π : Measure W)
              ≤ ∫ x, (|g x - f x| + s * (1 + cR)) ∂(π : Measure W) :=
                integral_mono_ae ((kk.integrable _).sub hf_int).abs (hgfi.add (integrable_const _)) hpt
            _ = ∫ x, |g x - f x| ∂(π : Measure W) + s * (1 + cR) := by
                rw [integral_add hgfi (integrable_const _), integral_const]; simp
            _ ≤ ε := by nlinarith
      -- density measures
      let D : BoundedContinuousFunction W ℝ → ProbabilityMeasure W → FiniteMeasure W :=
        fun k π' => ⟨(π' : Measure W).withDensity (fun x => ENNReal.ofReal (k x)),
          isFiniteMeasure_withDensity_ofReal (k.integrable (π' : Measure W)).hasFiniteIntegral⟩
      have hDint : ∀ k : BoundedContinuousFunction W ℝ, (∀ x, 0 ≤ k x) → ∀ π' : ProbabilityMeasure W,
          ∀ φ : W → ℝ, ∫ x, φ x ∂(D k π' : Measure W) = ∫ x, k x * φ x ∂(π' : Measure W) := by
        intro k hk π' φ
        change ∫ x, φ x ∂((π' : Measure W).withDensity (fun x => ((k x).toNNReal : ENNReal))) = _
        rw [integral_withDensity_eq_integral_smul (k.continuous.measurable.real_toNNReal)]
        congr 1; ext x; rw [NNReal.smul_def, Real.coe_toNNReal _ (hk x), smul_eq_mul]
      have hDcont : ∀ k : BoundedContinuousFunction W ℝ, (∀ x, 0 ≤ k x) → Continuous (D k) := by
        intro k hk
        rw [continuous_iff_continuousAt]; intro π0
        unfold ContinuousAt
        rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
        intro φ
        simp only [hDint k hk]
        have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (tendsto_id (x := 𝓝 π0)) (k * φ)
        simpa using this
      choose k B hk0 hkB hBlt hkint using fun n : ℕ => key (1 / ((n : ℝ) + 1)) (by positivity)
      have hconv : Tendsto (fun n => D (k n) π) atTop (𝓝 Θ.toFiniteMeasure) := by
        rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
        intro φ
        simp only [hDint _ (hk0 _), ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
          ← hf_smul]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          (?_ : Tendsto (fun n : ℕ => ‖φ‖ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0))
        · have hi1 : Integrable (fun x => k n x * φ x) (π : Measure W) := by
            have := ((k n) * φ).integrable (π : Measure W)
            rw [BoundedContinuousFunction.coe_mul] at this
            exact this
          have hint : Integrable (fun x => |k n x - f x|) (π : Measure W) :=
            (((k n).integrable _).sub hf_int).abs
          have hi2 : Integrable (fun x => f x * φ x) (π : Measure W) := by
            have h3 : Integrable (fun x => (k n x - f x) * φ x) (π : Measure W) := by
              refine Integrable.mono' (hint.const_mul ‖φ‖) ?_ (ae_of_all _ fun x => ?_)
              · exact (((k n).integrable _).sub hf_int).aestronglyMeasurable.mul
                  φ.continuous.aestronglyMeasurable
              · rw [Real.norm_eq_abs, abs_mul, mul_comm]
                gcongr
                rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm x
            have := hi1.sub h3
            refine this.congr (ae_of_all _ fun x => ?_)
            simp only [Pi.sub_apply]; ring
          rw [← integral_sub hi1 hi2]
          calc ‖∫ x, (k n x * φ x - f x * φ x) ∂(π : Measure W)‖
              ≤ ∫ x, ‖k n x * φ x - f x * φ x‖ ∂(π : Measure W) := norm_integral_le_integral_norm _
            _ ≤ ∫ x, ‖φ‖ * |k n x - f x| ∂(π : Measure W) := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                  (hint.const_mul _) (ae_of_all _ fun x => ?_)
                simp only
                rw [← sub_mul, Real.norm_eq_abs, abs_mul, mul_comm]
                gcongr
                rw [← Real.norm_eq_abs]; exact φ.norm_coe_le_norm x
            _ = ‖φ‖ * ∫ x, |k n x - f x| ∂(π : Measure W) := integral_const_mul _ _
            _ ≤ ‖φ‖ * (1 / ((n : ℝ) + 1)) := by gcongr; exact hkint n
        · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul ‖φ‖
      have hΘne : Θ.toFiniteMeasure ≠ 0 := by
        intro h; have := congrArg FiniteMeasure.mass h; simp at this
      have hconv' : Tendsto (fun n => (D (k n) π).normalize) atTop (𝓝 Θ) := by
        have := FiniteMeasure.tendsto_normalize_of_tendsto hconv hΘne
        rwa [ProbabilityMeasure.toFiniteMeasure_normalize_eq_self] at this
      obtain ⟨n, hn⟩ := (hconv'.eventually_mem (hO.mem_nhds hΘO)).exists
      set k0 := k n with hk0_def
      have hk0n : ∀ x, 0 ≤ k0 x := hk0 n
      have hcont := hDcont k0 hk0n
      have hmass : ∀ π' : ProbabilityMeasure W, ((D k0 π').mass : ℝ) = ∫ x, k0 x ∂(π' : Measure W) := by
        intro π'
        have := hDint k0 hk0n π' (fun _ => 1)
        simp only [mul_one] at this
        rw [← this, integral_const, smul_eq_mul, mul_one]
        rfl
      have hB0 : 0 ≤ B n := le_trans (hk0n (Classical.arbitrary W)) (hkB n _)
      have hpos : 0 < ((D k0 π).mass : ℝ) := by
        rw [hmass]
        have := hBlt n
        nlinarith
      have hne0 : ∀ π' : ProbabilityMeasure W, 0 < ((D k0 π').mass : ℝ) → D k0 π' ≠ 0 := by
        intro π' h
        rw [← FiniteMeasure.mass_nonzero_iff]
        intro h'; rw [h'] at h; simp at h
      have h1 : ∀ᶠ π' in 𝓝 π, (D k0 π').normalize ∈ O :=
        (FiniteMeasure.tendsto_normalize_of_tendsto (hcont.tendsto π) (hne0 π hpos)).eventually_mem
          (hO.mem_nhds hn)
      have hgc : Continuous fun π' : ProbabilityMeasure W => cR * ((D k0 π').mass : ℝ) :=
        continuous_const.mul (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp hcont))
      have h2 : ∀ᶠ π' in 𝓝 π, B n < cR * ((D k0 π').mass : ℝ) := by
        refine (hgc.tendsto π).eventually (lt_mem_nhds ?_)
        rw [hmass]; exact hBlt n
      filter_upwards [h1, h2] with π' h1 h2
      refine ⟨_, ?_, h1⟩
      have hmpos : 0 < ((D k0 π').mass : ℝ) := by
        by_contra hc; push Not at hc; nlinarith
      show ((D k0 π').normalize : Measure W) ≤ ENNReal.ofReal cR • (π' : Measure W)
      rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (hne0 π' hmpos)]
      rw [Measure.le_iff]
      intro s hs
      rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul]
      have hD : (D k0 π' : Measure W) s ≤ ENNReal.ofReal (B n) * (π' : Measure W) s := by
        change ((π' : Measure W).withDensity (fun x => ENNReal.ofReal (k0 x))) s ≤ _
        rw [withDensity_apply _ hs, ← setLIntegral_const]
        exact lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hkB n x))
      have hcoef : ((D k0 π').mass⁻¹ : NNReal) • ENNReal.ofReal (B n) ≤ ENNReal.ofReal cR := by
        rw [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv,
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        rw [inv_mul_le_iff₀ hmpos]; linarith
      calc ((D k0 π').mass⁻¹ : NNReal) • (D k0 π' : Measure W) s
          ≤ ((D k0 π').mass⁻¹ : NNReal) • (ENNReal.ofReal (B n) * (π' : Measure W) s) := by
            rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul]
            gcongr
        _ = (((D k0 π').mass⁻¹ : NNReal) • ENNReal.ofReal (B n)) * (π' : Measure W) s := by
            rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_assoc]
        _ ≤ ENNReal.ofReal cR * (π' : Measure W) s := by gcongr
