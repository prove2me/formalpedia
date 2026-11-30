-- Prove2me | solution 1 for MultiViewRedundancy.general_direct_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T20:02:13.290984+00:00
-- url     : https://prove2.me/submissions/360015e6-9e28-4c70-9afd-b28b0b22c91d

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution {X Z H : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace H] [StandardBorelSpace X] [StandardBorelSpace Z]
    (ν : Measure (X × Z)) [IsProbabilityMeasure ν]
    (ρH : Measure H) [IsProbabilityMeasure ρH] (κX : Kernel H X) (κZ : Kernel H Z)
    [IsMarkovKernel κX] [IsMarkovKernel κZ] (hH : IsHiddenVariable ν ρH κX κZ)
    (hκX : ∀ᵐ h ∂ρH, κX h ≪ ν.fst) (hκZ : ∀ᵐ h ∂ρH, κZ h ≪ ν.snd)
    (m : ℕ) (hm : 0 < m) :
    ∃ (η : X → Fin m → ℝ) (ψ : Z → Fin m → ℝ), Measurable η ∧ Measurable ψ ∧
      epsDirect ν η ψ ≤ hiddenVar ν ρH κX κZ / m := by
  classical
  by_cases hinf : hiddenVar ν ρH κX κZ = ⊤
  · refine ⟨fun _ _ => 0, fun _ _ => 0, measurable_const, measurable_const, ?_⟩
    simp [hinf, ENNReal.top_div_of_ne_top]
  let a := fun h x => (Kernel.rnDeriv κX (Kernel.const H ν.fst) h x).toReal
  let b := fun h z => (Kernel.rnDeriv κZ (Kernel.const H ν.snd) h z).toReal
  suffices ∃ hs : Fin m → H, epsDirect ν (fun x i => a (hs i) x / m)
      (fun z i => b (hs i) z) ≤ hiddenVar ν ρH κX κZ / m by
    obtain ⟨hs, hhs⟩ := this
    refine ⟨_, _, ?_, ?_, hhs⟩
    · apply measurable_pi_lambda
      intro i
      dsimp [a]
      fun_prop
    · apply measurable_pi_lambda
      intro i
      dsimp [b]
      fun_prop
  let err (hs : Fin m → H) := epsDirect ν (fun x i => a (hs i) x / m) (fun z i => b (hs i) z)
  let μ := Measure.pi (fun _ : Fin m => ρH)
  have hmeas : Measurable err := by
    dsimp [err,epsDirect,innerEmb,a,b,densityRatio]
    fun_prop
  obtain ⟨hs,hhs⟩ := exists_le_lintegral (μ := μ) hmeas.aemeasurable
  refine ⟨hs,hhs.trans ?_⟩
  unfold err epsDirect innerEmb
  let P := ν.fst.prod ν.snd
  let T (p : X × Z) (h : H) := a h p.1 * b h p.2
  let D (p : X × Z) (h : H) := ENNReal.ofReal (T p h)
  have hT : Measurable (Function.uncurry T) := by dsimp [T,a,b,Function.uncurry]; fun_prop
  have hD : Measurable (Function.uncurry D) := hT.ennreal_ofReal
  have hnon (p : X × Z) (h : H) : 0 ≤ T p h := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hprod : ∀ᵐ h ∂ρH, (κX h).prod (κZ h) = P.withDensity (fun p => D p h) := by
    filter_upwards [hκX,hκZ] with h hx hz
    have ex : ν.fst.withDensity (fun x => ENNReal.ofReal (a h x)) = κX h := by
      refine (withDensity_congr_ae ?_).trans ((κX h).withDensity_rnDeriv_eq _ hx)
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κX) (η := Kernel.const H ν.fst) (a := h),
        (κX h).rnDeriv_ne_top ν.fst] with x he hf
      simpa [a,he,hf] using (ENNReal.ofReal_toReal hf)
    have ez : ν.snd.withDensity (fun z => ENNReal.ofReal (b h z)) = κZ h := by
      refine (withDensity_congr_ae ?_).trans ((κZ h).withDensity_rnDeriv_eq _ hz)
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := κZ) (η := Kernel.const H ν.snd) (a := h),
        (κZ h).rnDeriv_ne_top ν.snd] with z he hf
      simpa [b,he,hf] using (ENNReal.ofReal_toReal hf)
    rw [← ex, ← ez, prod_withDensity (by dsimp [a]; fun_prop) (by dsimp [b]; fun_prop)]
    simp [P,D,T,ENNReal.ofReal_mul ENNReal.toReal_nonneg,a]
  have hmix : P.withDensity (fun p => ∫⁻ h, D p h ∂ρH) = ν := by
    ext s hs'
    rw [withDensity_apply _ hs', show ν = ρH.bind (κX.prod κZ) from hH,
      Measure.bind_apply hs' (κX.prod κZ).measurable.aemeasurable,
      lintegral_lintegral_swap hD.aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hprod] with h hh
    rw [Kernel.prod_apply, hh, withDensity_apply _ hs']
  have hrn := P.rnDeriv_withDensity (hD.lintegral_prod_right' (ν := ρH))
  dsimp only [Function.uncurry] at hrn
  rw [hmix] at hrn
  have unbiased : ∀ᵐ p ∂P, ∫ h, T p h ∂ρH = densityRatio ν p.1 p.2 := by
    filter_upwards [hrn] with p hp
    change _ = (ν.rnDeriv P p).toReal
    rw [hp, ← integral_toReal (hD.of_uncurry_left.aemeasurable) (Filter.Eventually.of_forall fun h => ENNReal.ofReal_lt_top)]
    simp [D,hnon]
  let Q := P.prod ρH
  let E : (X × Z) × H ≃ᵐ X × Z × H := MeasurableEquiv.prodAssoc
  let U (t : X × Z × H) := a t.2.2 t.1 * b t.2.2 t.2.1
  have hmap : Q.map E = ν.fst.prod (ν.snd.prod ρH) := (measurePreserving_prodAssoc _ _ _).map_eq
  have hV : evariance (Function.uncurry T) Q = hiddenVar ν ρH κX κZ := by
    change _ = evariance U (ν.fst.prod (ν.snd.prod ρH))
    rw [← hmap]
    simp_rw [evariance, lintegral_map_equiv, integral_map_equiv]
    rfl
  have hL := (evariance_lt_top_iff_memLp hT.aestronglyMeasurable).1 (lt_top_iff_ne_top.2 (hV ▸ hinf))
  have hsx (p : X × Z) : Measurable (T p) := hT.of_uncurry_left
  have hsections : ∀ᵐ p ∂P, MemLp (T p) 2 ρH := by
    filter_upwards [(integrable_prod_iff hL.integrable_sq.1).1 hL.integrable_sq |>.1] with p hp
    exact (memLp_two_iff_integrable_sq (hsx p).aestronglyMeasurable).2 hp
  let c := ∫ t, Function.uncurry T t ∂Q
  have hvbound : (∫⁻ p, evariance (T p) ρH ∂P) ≤ hiddenVar ν ρH κX κZ := by
    rw [← hV, evariance_eq_lintegral_ofReal, lintegral_prod (μ := P) (ν := ρH) _ (by fun_prop)]
    apply lintegral_mono_ae
    filter_upwards [hsections] with p hf
    have hc : MemLp (fun h => T p h - c) 2 ρH := hf.sub (memLp_const c)
    change evariance (T p) ρH ≤ ∫⁻ h, ENNReal.ofReal ((T p h - c)^2) ∂ρH
    rw [← ofReal_variance hf, ← ofReal_integral_eq_lintegral_ofReal hc.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← variance_sub_const hf.1 c]
    exact variance_le_expectation_sq hc.1
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  let avg (x : X × Z) (v : Fin m → H) := (m:ℝ)⁻¹ * ∑ i, T x (v i)
  have hmoment : ∀ᵐ x ∂P,
      (∫⁻ v, ENNReal.ofReal ((avg x v - densityRatio ν x.1 x.2)^2) ∂μ) =
        evariance (fun z => T x z) ρH / m := by
    filter_upwards [unbiased,hsections] with x hu hx
    let f := fun z => T x z
    let g := fun (i : Fin m) (v : Fin m → H) => f (v i)
    have hg (i : Fin m) : MemLp (g i) 2 μ :=
      hx.comp_measurePreserving (measurePreserving_eval _ i)
    have hs : MemLp (∑ i, g i) 2 μ := memLp_finsetSum' _ fun i _ => hg i
    have ha : MemLp (avg x) 2 μ := by
      simpa [avg, g, f, Finset.sum_apply] using hs.const_mul ((m:ℝ)⁻¹)
    have hgi (i : Fin m) : ∫ v, g i v ∂μ = densityRatio ν x.1 x.2 := by
      rw [← hu]
      have he := (measurePreserving_eval (fun _ : Fin m => ρH) i).map_eq
      exact (integral_map_of_stronglyMeasurable (measurable_pi_apply i)
        (hsx x).stronglyMeasurable).symm.trans (congrArg (fun μ => ∫ z, f z ∂μ) he)
    have hmean : ∫ v, avg x v ∂μ = densityRatio ν x.1 x.2 := by
      unfold avg
      rw [integral_const_mul, integral_finsetSum]
      · change (m:ℝ)⁻¹ * ∑ i, (∫ v, g i v ∂μ) = _
        simp [hgi, hmR.ne']
      · exact fun i _ => (hg i).integrable (by norm_num)
    have hvar : variance (avg x) μ = variance f ρH / m := by
      change variance (fun v => (m:ℝ)⁻¹ * ∑ i, f (v i)) μ = _
      rw [variance_const_mul]
      have hp := variance_sum_pi (μ := fun _ : Fin m => ρH)
        (X := fun _ => f) (fun _ => hx)
      simp at hp
      rw [show (fun v : Fin m → H => ∑ i, f (v i)) = ∑ i, g i by ext v; simp [g]]
      rw [show variance (∑ i, g i) μ = _ from hp]
      field_simp
    rw [← hmean, ← evariance_eq_lintegral_ofReal, ← ofReal_variance ha, hvar,
      ENNReal.ofReal_div_of_pos hmR, ofReal_variance hx]
    simp
  have hfun : Measurable (fun q : (Fin m → H) × (X × Z) =>
      ENNReal.ofReal ((avg q.2 q.1 - densityRatio ν q.2.1 q.2.2)^2)) := by
    dsimp [avg,T,a,b,densityRatio]
    fun_prop
  have havg (p : X × Z) (v : Fin m → H) :
      (∑ i, a (v i) p.1 / m * b (v i) p.2) = avg p v := by
    simp only [avg,Finset.mul_sum,T,div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intros
    ring
  simp_rw [havg]
  rw [lintegral_lintegral_swap hfun.aemeasurable, lintegral_congr_ae hmoment]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ (by simp [hm.ne'])]
  exact mul_le_mul_of_nonneg_right hvbound bot_le

end MultiViewRedundancy
