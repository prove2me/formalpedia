-- Prove2me | solution 1 for AlignmentUniformity.uniformity_loss_range
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:58:17.393423+00:00
-- url     : https://prove2.me/submissions/2f350d1b-2004-456d-90bf-4fc1ef643478

import Mathlib
import Definitions.hex_b6.hex_fb.Def_AlignmentUniformity_Basic

open MeasureTheory Filter Topology

namespace AlignmentUniformity

theorem _root_.solution {n m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t)
    (pdata : Measure (Vec n)) [IsProbabilityMeasure pdata]
    (f : Vec n → Vec m) (hf : IsEncoder f) :
    -2 * t + Real.log (hyp0F1 ((m : ℝ) / 2) (t ^ 2)) ≤ uniformLoss pdata f t ∧
      uniformLoss pdata f t ≤ 0 ∧
      (uniformLoss pdata f t = -2 * t + Real.log (hyp0F1 ((m : ℝ) / 2) (t ^ 2)) ↔
        PerfectlyUniform pdata f) ∧
      (uniformLoss pdata f t = 0 ↔ ∃ u : Vec m, ∀ᵐ x ∂pdata, f x = u) ∧
      StrictAntiOn (fun m' : ℕ => -2 * t + Real.log (hyp0F1 ((m' : ℝ) / 2) (t ^ 2)))
        (Set.Ici 1) ∧
      Tendsto (fun m' : ℕ => -2 * t + Real.log (hyp0F1 ((m' : ℝ) / 2) (t ^ 2))) atTop
        (𝓝 (-2 * t)) := by
  have bound {g : Vec n → ℝ} (hn : ∀ u, 0 ≤ g u) (hb : ∀ u, g u ≤ 1) :
      ∫ u, g u ∂pdata ≤ 1 := by
    simpa using integral_mono_of_nonneg (ae_of_all _ hn) (integrable_const (μ := pdata) (1:ℝ)) (ae_of_all _ hb)
  have upper : uniformLoss pdata f t ≤ 0 := by
    unfold uniformLoss
    apply Real.log_nonpos
    · exact integral_nonneg fun x => integral_nonneg fun y => (Real.exp_pos _).le
    · apply bound (fun x => integral_nonneg fun y => (Real.exp_pos _).le)
      intro x
      apply bound (fun y => (Real.exp_pos _).le)
      intro y
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
  let K (x y : Vec n) := gaussKernel t (f x) (f y)
  let p (x : Vec n) := ∫ y, K x y ∂pdata
  let a := Real.exp (-4*t)
  have ha : 0 < a := Real.exp_pos _
  have kb (x y : Vec n) : K x y ∈ Set.Icc a 1 := by
    have h := norm_sub_le (f x) (f y)
    rw [hf.2,hf.2] at h
    have h2 : ‖f x-f y‖^2 ≤ (2:ℝ)^2 := by gcongr; linarith
    exact ⟨Real.exp_le_exp.mpr (by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr h2)]),
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))⟩
  have km (x : Vec n) : Measurable (K x) :=
    ((measurable_const.mul (((measurable_const.sub hf.1).norm).pow_const 2))).exp
  have ki (x : Vec n) := (memLp_of_bounded (ae_of_all pdata (kb x)) (km x).aestronglyMeasurable 1).integrable (by simp)
  have pb (x : Vec n) : p x ∈ Set.Icc a 1 := by
    exact ⟨by simpa [p] using integral_mono (integrable_const (μ := pdata) a) (ki x) (fun y => (kb x y).1),
      by simpa [p] using integral_mono (ki x) (integrable_const (μ := pdata) (1:ℝ)) (fun y => (kb x y).2)⟩
  have pm : Measurable p := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f := fun z : Vec n × Vec n => K z.1 z.2)
    exact ((measurable_const.mul (((hf.1.comp measurable_fst).sub (hf.1.comp measurable_snd)).norm.pow_const 2))).exp.stronglyMeasurable
  have pi := (memLp_of_bounded (ae_of_all pdata pb) pm.aestronglyMeasurable 1).integrable (by simp)
  have lower : a ≤ ∫ x, p x ∂pdata := by
    simpa using integral_mono (integrable_const (μ := pdata) a) pi (fun x => (pb x).1)
  have endpoint : uniformLoss pdata f t = 0 ↔ ∃ u : Vec m, ∀ᵐ x ∂pdata, f x = u := by
    change Real.log (∫ x, p x ∂pdata) = 0 ↔ _
    rw [← Real.log_one,Real.log_injOn_pos.eq_iff (show 0 < ∫ x, p x ∂pdata from ha.trans_le lower) (Set.mem_Ioi.mpr (zero_lt_one : (0:ℝ) < 1))]
    constructor
    · intro h
      obtain ⟨x,hx⟩ := ((integral_eq_iff_of_ae_le pi (integrable_const _) (ae_of_all _ fun y => (pb y).2)).mp (by simpa using h)).exists
      refine ⟨f x, ?_⟩
      have ae := (integral_eq_iff_of_ae_le (ki x) (integrable_const (μ := pdata) (1:ℝ)) (ae_of_all _ fun y => (kb x y).2)).mp (by simpa [p] using hx)
      filter_upwards [ae] with y hy
      change Real.exp (-t * ‖f x-f y‖^2) = 1 at hy
      have hz := Real.exp_injective (hy.trans Real.exp_zero.symm)
      have hn := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr ht.ne')
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))).symm
    · rintro ⟨u,hu⟩
      have ae : p =ᵐ[pdata] fun _ => 1 := by
        filter_upwards [hu] with x hx
        have hk : K x =ᵐ[pdata] fun _ => 1 := by
          filter_upwards [hu] with y hy
          simp [K,gaussKernel,hx,hy]
        simp [p,integral_congr_ae hk]
      simp [integral_congr_ae ae]
  let z := t^2
  let H (a : ℝ) (n : ℕ) := z^n / ((ascPochhammer ℝ n).eval a * (n.factorial:ℝ))
  have hp {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 ≤ H a n :=
    div_nonneg (pow_nonneg (sq_nonneg _) _) (mul_nonneg (ascPochhammer_pos _ _ ha).le (by positivity))
  have major {a : ℝ} (ha : 0 < a) (n : ℕ) :
      H a n ≤ (z/a)^n / (n.factorial:ℝ) := by
    have lower : a^n ≤ (ascPochhammer ℝ n).eval a := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ascPochhammer_succ_eval]
        exact mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) n] : a ≤ a+n) ha.le (ascPochhammer_pos _ _ ha).le
    rw [div_pow,div_div]
    exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) _) (by positivity) (mul_le_mul_of_nonneg_right lower (by positivity))
  have summ {a : ℝ} (ha : 0 < a) : Summable (H a) :=
    Summable.of_nonneg_of_le (hp ha) (major ha) (Real.summable_pow_div_factorial _)
  have hypAnti : StrictAntiOn (fun a : ℝ => hyp0F1 a z) (Set.Ioi 0) := by
    intro a ha b hb hab
    change 0 < a at ha
    change 0 < b at hb
    have mono (n : ℕ) : (ascPochhammer ℝ n).eval a ≤ (ascPochhammer ℝ n).eval b := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [ascPochhammer_succ_eval,ascPochhammer_succ_eval]
        exact mul_le_mul ih (by linarith) (by positivity : 0 ≤ a+n) (ascPochhammer_pos _ _ hb).le
    apply Summable.tsum_lt_tsum (f := H b) (g := H a) (i := 1) _ _ (summ hb) (summ ha)
    · intro n
      exact div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg _) _) (mul_pos (ascPochhammer_pos _ _ ha) (by positivity)) (mul_le_mul_of_nonneg_right (mono n) (by positivity))
    · simpa [H] using div_lt_div_of_pos_left (sq_pos_of_pos ht) ha hab
  have hypBounds (a : ℝ) (ha : 0 < a) : 1 ≤ hyp0F1 a z ∧ hyp0F1 a z ≤ Real.exp (z/a) := by
    constructor
    · simpa [H,hyp0F1] using (summ ha).le_tsum 0 (fun n _ => hp ha n)
    · have h := (summ ha).tsum_le_tsum (major ha) (Real.summable_pow_div_factorial _)
      simpa only [hyp0F1,H,(NormedSpace.expSeries_div_hasSum_exp (z/a)).tsum_eq, Real.exp_eq_exp_ℝ] using h
  have hLim : Tendsto (fun a : ℝ => hyp0F1 a z) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h := fun a : ℝ => Real.exp (z/a))
    · simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop (atTop : Filter ℝ)))
    · exact (eventually_gt_atTop 0).mono fun a ha => (hypBounds a ha).1
    · exact (eventually_gt_atTop 0).mono fun a ha => (hypBounds a ha).2
  have anti : StrictAntiOn (fun k : ℕ => -2*t + Real.log (hyp0F1 ((k:ℝ)/2) z)) (Set.Ici 1) := by
    intro i hi j hj hij
    have ia : 0 < (i:ℝ)/2 := by
      have : 0 < i := by change 1 ≤ i at hi; omega
      positivity
    have ja : 0 < (j:ℝ)/2 := by
      have : 0 < j := by omega
      positivity
    apply add_lt_add_right
    exact Real.log_lt_log (lt_of_lt_of_le zero_lt_one (hypBounds _ ja).1) (hypAnti ia ja (by gcongr))
  have dimLimit : Tendsto (fun k : ℕ => -2*t + Real.log (hyp0F1 ((k:ℝ)/2) z)) atTop (𝓝 (-2*t)) := by
    have h := hLim.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
    simpa [Function.comp_def] using ((Real.continuousAt_log one_ne_zero).tendsto.comp h).const_add (-2*t)
  have numeric (d : ℕ) : energy (gaussKernel t) (sphereUnif (d+1)) (sphereUnif (d+1)) = Real.exp (-2*t)*hyp0F1 (((d:ℝ)+1)/2) z ∧
      ∀ μ : Measure (Vec (d+1)), IsSphereProb μ →
        energy (gaussKernel t) (sphereUnif (d+1)) (sphereUnif (d+1)) ≤ energy (gaussKernel t) μ μ ∧
        (energy (gaussKernel t) μ μ = energy (gaussKernel t) (sphereUnif (d+1)) (sphereUnif (d+1)) → μ = sphereUnif (d+1)) := by
    classical
    have sphereProb : IsSphereProb (sphereUnif (d+1)) := by
      let σ := (volume : Measure (Vec (d+1))).toSphere
      have h0 : σ Set.univ ≠ 0 := by
        exact mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
      haveI : IsProbabilityMeasure ((σ Set.univ)⁻¹ • σ) :=
        ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
      constructor
      · exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
      · unfold sphereUnif
        rw [Measure.map_apply measurable_subtype_coe (Metric.isClosed_sphere.measurableSet.compl)]
        simp
    let E := Vec (d+1)
    let σ := sphereUnif (d+1)
    let cone (S : Set E) := Set.image2 (fun (r : ℝ) (x : E) => r • x)
      (Set.Ioo 0 1) ((Metric.sphere 0 1) ∩ S)
    have form (S : Set E) (hS : MeasurableSet S) :
        σ S = ((volume : Measure E).toSphere Set.univ)⁻¹ *
          ((Module.finrank ℝ E : ENNReal) * volume (cone S)) := by
      unfold σ sphereUnif
      rw [Measure.map_apply measurable_subtype_coe hS, Measure.smul_apply,
          Measure.toSphere_apply' _ (measurable_subtype_coe hS)]
      congr 3
      dsimp [cone]
      congr 1
      ext x
      simp [and_comm]
    have inv (L : E ≃ₗᵢ[ℝ] E) : σ.map L = σ := by
      ext S hS
      rw [Measure.map_apply L.continuous.measurable hS, form _ (L.continuous.measurable hS), form _ hS]
      have he : cone (L ⁻¹' S) = L ⁻¹' cone S := by
        ext x
        constructor
        · rintro ⟨r,hr,y,⟨hy,hs⟩,rfl⟩
          exact ⟨r,hr,L y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.norm_map] using hy,hs⟩,(L.map_smul r y).symm⟩
        · rintro ⟨r,hr,y,⟨hy,hs⟩,h⟩
          refine ⟨r,hr,L.symm y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.symm.norm_map] using hy,by simpa using hs⟩, L.injective ?_⟩
          simpa using h
      rw [he, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]
    have pot (x y : E) (h : ‖x‖ = ‖y‖) :
        (∫ v, gaussKernel t x v ∂σ) = ∫ v, gaussKernel t y v ∂σ := by
      let L := (Submodule.span ℝ {x-y})ᗮ.reflection
      have hL : L x = y := Submodule.reflection_sub h
      calc
        _ = ∫ v, gaussKernel t y (L v) ∂σ := by
          apply integral_congr_ae
          filter_upwards with v
          rw [← hL]
          simp only [gaussKernel, ← L.map_sub, L.norm_map]
        _ = ∫ v, gaussKernel t y v ∂(σ.map L) := by
          rw [integral_map L.continuous.measurable.aemeasurable]
          unfold gaussKernel
          fun_prop
        _ = _ := by rw [inv]
    have minimum : ∀ μ : Measure (Vec (d+1)), IsSphereProb μ →
        energy (gaussKernel t) σ σ ≤ energy (gaussKernel t) μ μ ∧
          (energy (gaussKernel t) μ μ = energy (gaussKernel t) σ σ → μ = σ) := by
      intro μ hμ
      letI := sphereProb.1
      letI := hμ.1
      let u : E := EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)
      have hu : ‖u‖ = 1 := (EuclideanSpace.norm_single (0 : Fin (d+1)) (1 : ℝ)).trans norm_one
      let c := ∫ v, gaussKernel t u v ∂σ
      have mixed (ν : Measure E) (hν : IsSphereProb ν) : energy (gaussKernel t) ν σ = c := by
        letI := hν.1
        have he : ∀ᵐ x ∂ν, x ∈ Metric.sphere 0 1 := ae_iff.mpr hν.2
        calc
          _ = ∫ _ : E, c ∂ν := by
            apply integral_congr_ae
            filter_upwards [he] with x hx
            exact pot x u (by rw [hu]; exact mem_sphere_zero_iff_norm.mp hx)
          _ = c := by simp
      have rev : energy (gaussKernel t) σ μ = energy (gaussKernel t) μ σ := by
        unfold energy
        have hi : Integrable (Function.uncurry (gaussKernel (k := d+1) t)) (σ.prod μ) := by
          apply Integrable.of_bound (C := 1)
          · unfold Function.uncurry gaussKernel
            fun_prop
          · filter_upwards with p
            simp only [Function.uncurry,gaussKernel,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
        rw [integral_integral_swap hi]
        apply integral_congr_ae
        filter_upwards with x
        apply integral_congr_ae
        filter_upwards with y
        unfold gaussKernel
        rw [norm_sub_rev]
      have strict (ν₁ ν₂ : Measure (Vec (d+1))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
          0 ≤ signedEnergy (gaussKernel t) ν₁ ν₂ ∧
            (signedEnergy (gaussKernel t) ν₁ ν₂ = 0 → ν₁ = ν₂) := by
        let s := Real.sqrt (2*t)
        have hs : s ^ 2 = 2*t := Real.sq_sqrt (by positivity)
        have spectral (u v : Vec (d+1)) :
            (gaussKernel t u v : ℂ) = charFun (ProbabilityTheory.stdGaussian (Vec (d+1))) (s • (u-v)) := by
          rw [ProbabilityTheory.charFun_stdGaussian, gaussKernel, Complex.ofReal_exp]
          congr 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          push_cast
          have hs' : (s : ℂ)^2 = 2*(t : ℂ) := by exact_mod_cast hs
          linear_combination (‖u-v‖ : ℂ)^2 / 2 * hs'
        let γ := ProbabilityTheory.stdGaussian (Vec (d+1))
        let P (z x : Vec (d+1)) := Complex.exp ((inner ℝ x (s • z) : ℝ) * Complex.I)
        let F (z : Vec (d+1)) (p : Vec (d+1) × Vec (d+1)) :=
          P z p.1 * (starRingEnd ℂ) (P z p.2)
        have mass (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
            (energy (gaussKernel t) μ ν : ℂ) =
              ∫ z, charFun μ (s • z) * (starRingEnd ℂ) (charFun ν (s • z)) ∂γ := by
          have intF : Integrable (Function.uncurry F) (γ.prod (μ.prod ν)) := by
            apply Integrable.of_bound (C := 1)
            · unfold Function.uncurry F P
              fun_prop
            · filter_upwards with x
              simp [Function.uncurry, F, P, Complex.norm_exp_ofReal_mul_I]
          have eqF (x y : Vec (d+1)) : (gaussKernel t x y : ℂ) = ∫ z, F z (x,y) ∂γ := by
            rw [spectral, charFun_apply]
            apply integral_congr_ae
            filter_upwards with z
            dsimp [F,P]
            rw [← Complex.exp_conj, ← Complex.exp_add]
            congr 1
            simp [real_inner_smul_right, inner_sub_right, real_inner_comm z, mul_sub]
            <;> ring
          have ki : Integrable (fun p : Vec (d+1) × Vec (d+1) => (gaussKernel t p.1 p.2 : ℂ)) (μ.prod ν) := by
            apply Integrable.of_bound (C := 1)
            · unfold gaussKernel
              fun_prop
            · filter_upwards with p
              rw [Complex.norm_real, Real.norm_eq_abs, gaussKernel, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
          unfold energy
          push_cast
          simp_rw [← integral_complex_ofReal]
          rw [← integral_prod _ ki]
          calc
            _ = ∫ p, ∫ z, F z p ∂γ ∂(μ.prod ν) := integral_congr_ae (ae_of_all _ fun p => eqF p.1 p.2)
            _ = _ := by
              rw [← integral_integral_swap intF]
              apply integral_congr_ae
              filter_upwards [intF.prod_right_ae] with z hz
              rw [integral_prod (F z) hz]
              simp [F,P, integral_const_mul, integral_mul_const, integral_conj, charFun_apply]
        let A (μ : Measure (Vec (d+1))) (z : Vec (d+1)) := charFun μ (s • z)
        let B (μ ν : Measure (Vec (d+1))) (z : Vec (d+1)) := A μ z * (starRingEnd ℂ) (A ν z)
        have cont (μ : Measure (Vec (d+1))) [IsFiniteMeasure μ] : Continuous (A μ) :=
          continuous_charFun.comp (show Continuous (fun z : Vec (d+1) => s • z) by fun_prop)
        have intB (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Integrable (B μ ν) γ := by
          apply Integrable.of_bound (C := μ.real Set.univ * ν.real Set.univ)
          · exact ((cont μ).mul (Complex.continuous_conj.comp (cont ν))).aestronglyMeasurable
          · filter_upwards with z
            simpa [B,A] using mul_le_mul (norm_charFun_le (μ := μ) (s • z))
              (norm_charFun_le (μ := ν) (s • z)) (norm_nonneg _) (by positivity)
        let D (z : Vec (d+1)) := ‖A ν₁ z - A ν₂ z‖ ^ 2
        have diff (z : Vec (d+1)) : (D z : ℂ) =
            B ν₁ ν₁ z - B ν₁ ν₂ z - B ν₂ ν₁ z + B ν₂ ν₂ z := by
          simp only [D, Complex.ofReal_pow, B]
          rw [← Complex.mul_conj', map_sub]
          ring
        have integr : Integrable D γ := by
          refine Integrable.of_bound (f := D) (C := (ν₁.real Set.univ + ν₂.real Set.univ)^2) ?_ ?_
          · exact (((cont ν₁).sub (cont ν₂)).norm.pow 2).aestronglyMeasurable
          · filter_upwards with z
            change ‖(‖A ν₁ z - A ν₂ z‖ ^ 2 : ℝ)‖ ≤ _
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            apply pow_le_pow_left₀ (norm_nonneg _) _ 2
            exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
        have rep : signedEnergy (gaussKernel t) ν₁ ν₂ = ∫ z, D z ∂γ := by
          apply Complex.ofReal_injective
          rw [← integral_complex_ofReal]
          simp_rw [diff]
          rw [integral_add (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x - B ν₂ ν₁ x) (((intB _ _).sub (intB _ _)).sub (intB _ _)) (intB _ _),
            integral_sub (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x) ((intB _ _).sub (intB _ _)) (intB _ _), integral_sub (intB ν₁ ν₁) (intB ν₁ ν₂)]
          simp [signedEnergy, mass, B,A]
        rw [rep]
        refine ⟨integral_nonneg (fun z => sq_nonneg _), ?_⟩
        intro he
        have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all γ (fun z => (sq_nonneg _ : 0 ≤ D z))) integr).mp he
        have ha : A ν₁ =ᵐ[γ] A ν₂ := by
          filter_upwards [hz] with z hz
          simpa [D,sub_eq_zero] using hz
        haveI : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
          ⟨fun U ho hn he => ho.measure_ne_zero (μ := volume) hn
            (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero he)⟩
        haveI : γ.IsOpenPosMeasure := by
          dsimp [γ]
          rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
          exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (fun x => ⟨WithLp.ofLp x, rfl⟩)
        have allz := Measure.eq_of_ae_eq ha (cont ν₁) (cont ν₂)
        apply Measure.ext_of_charFun
        funext z
        have h := congrFun allz (s⁻¹ • z)
        simpa [A,smul_smul, mul_inv_cancel₀ (show s ≠ 0 from (Real.sqrt_pos.mpr (by positivity)).ne')] using h
      have H := strict μ σ
      have red : signedEnergy (gaussKernel t) μ σ = energy (gaussKernel t) μ μ - c := by
        rw [signedEnergy, rev, mixed μ hμ, mixed σ sphereProb]
        ring
      rw [red] at H
      change energy (gaussKernel t) σ σ ≤ _ ∧ (_ = energy (gaussKernel t) σ σ → _)
      rw [mixed σ sphereProb]
      exact ⟨sub_nonneg.mp H.1, fun h => H.2 (sub_eq_zero.mpr h)⟩
    letI : IsProbabilityMeasure σ := sphereProb.1
    let e (i : Fin (d+1)) := EuclideanSpace.single i (1:ℝ)
    have en (i : Fin (d+1)) : ‖e i‖ = 1 := (EuclideanSpace.norm_single i (1:ℝ)).trans norm_one
    have es (i : Fin (d+1)) (y : Vec (d+1)) : inner ℝ (e i) y = y i := by simp [e,EuclideanSpace.inner_single_left]
    have hs : ∀ᵐ y ∂σ, ‖y‖ = 1 := (show ∀ᵐ y ∂σ, y ∈ Metric.sphere 0 1 from ae_iff.mpr sphereProb.2).mono fun _ h => mem_sphere_zero_iff_norm.mp h
    have coord (i : Fin (d+1)) (y : Vec (d+1)) (hy : ‖y‖ = 1) : |y i| ≤ 1 := by
      simpa only [es,en,hy,one_mul] using abs_real_inner_le_norm (e i) y
    let mom (n : ℕ) (x : Vec (d+1)) := ∫ y, (inner ℝ x y)^n ∂σ
    let A (n : ℕ) := ∫ y : Vec (d+1), (y 0)^n ∂σ
    have radial (n : ℕ) (x : Vec (d+1)) : mom n x = ‖x‖^n * A n := by
      let v := ‖x‖ • e 0
      have hv : ‖x‖ = ‖v‖ := by simp [v,norm_smul,en]
      let L := (Submodule.span ℝ {x-v})ᗮ.reflection
      have hL : L x = v := Submodule.reflection_sub hv
      calc
        _ = ∫ y, (inner ℝ v (L y))^n ∂σ := by
          apply integral_congr_ae
          filter_upwards with y
          rw [← hL,L.inner_map_map]
        _ = ∫ y, (inner ℝ v y)^n ∂(σ.map L) := by
          rw [integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
        _ = _ := by
          rw [inv]
          simp only [v,real_inner_smul_left,es,mul_pow,integral_const_mul,A]
    have odd (n : ℕ) : A (2*n+1) = 0 := by
      have h := radial (2*n+1) (-(e 0))
      have hn : Odd (2*n+1) := ⟨n,rfl⟩
      simp only [mom,inner_neg_left,es,hn.neg_pow,norm_neg,en,one_pow,one_mul,integral_neg] at h
      change -(A (2*n+1)) = A (2*n+1) at h
      linarith
    have crossint (i : Fin (d+1)) (j k : ℕ) :
        Integrable (fun y : Vec (d+1) => (y i)^j * (y 0)^k) σ := by
      refine Integrable.of_bound ?_ 1 ?_
      · fun_prop
      · filter_upwards [hs] with y hy
        simp only [Real.norm_eq_abs,abs_mul,abs_pow]
        exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (coord i y hy)) (by positivity) (pow_le_one₀ (abs_nonneg _) (coord 0 y hy))
    have recMom (n : ℕ) : ((d:ℝ)+2*n+1)*A (2*n+2) = (2*n+1)*A (2*n) := by
      let N := 2*n+2
      let q : ℝ := N.choose 2
      let B (i : Fin (d+1)) := ∫ y : Vec (d+1), (y i)^2*(y 0)^(2*n) ∂σ
      have comp (i : Fin (d+1)) (hi : i ≠ 0) : q * B i = (n+1:ℝ)*A N := by
        let h (j : ℕ) := (N.choose j : ℝ) * ∫ y : Vec (d+1), (y i)^j * (y 0)^(N-j) ∂σ
        let P : Polynomial ℝ := ∑ j ∈ Finset.range (N+1), Polynomial.monomial j (h j)
        have poly : P = Polynomial.C (A N) * (Polynomial.X^2 + 1)^(n+1) := by
          apply Polynomial.funext
          intro r
          have ih : inner ℝ (e i) (e 0) = 0 := by simp [es,e,EuclideanSpace.single_apply,hi,hi.symm]
          have norm : ‖r • e i + e 0‖^2 = r^2+1 := by
            rw [norm_add_sq_real,real_inner_smul_left,ih,norm_smul,en,en]
            simp [Real.norm_eq_abs,sq_abs]
          have v := radial N (r • e i + e 0)
          have nf : ‖r • e i + e 0‖^N = (r^2+1)^(n+1) := by rw [← norm,← pow_mul]; congr 1 <;> dsimp [N] <;> omega
          rw [nf] at v
          simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_C,Polynomial.eval_X]
          rw [mul_comm,← v]
          unfold P mom
          simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial,inner_add_left,real_inner_smul_left,es,add_pow,mul_pow]
          rw [integral_finsetSum]
          · apply Finset.sum_congr rfl
            intro j hj
            have eq (y : Vec (d+1)) : r^j * (y i)^j * (y 0)^(N-j) * (N.choose j : ℝ) =
                (r^j * N.choose j)*((y i)^j*(y 0)^(N-j)) := by ring
            simp only [eq,integral_const_mul,h]
            ring
          · intro j _
            exact (((crossint i j (N-j)).const_mul (r^j)).mul_const (N.choose j : ℝ)).congr
              (ae_of_all _ fun y => by change _ = r^j*(y i)^j*(y 0)^(N-j)*_; ring)
        have hc : ∀ k : ℕ, ((Polynomial.X^2+1 : Polynomial ℝ)^k).coeff 2 = k := by
          intro k
          induction k with
          | zero => norm_num [Polynomial.coeff_one]
          | succ k ih =>
            rw [pow_succ,mul_add,mul_one,Polynomial.coeff_add,← show 0+2=2 by decide,Polynomial.coeff_mul_X_pow]
            simp [ih,Polynomial.coeff_zero_eq_eval_zero]
            ring
        have h2 := congrArg (fun p : Polynomial ℝ => p.coeff 2) poly
        have hn : 2 < N+1 := by dsimp [N]; omega
        have p2 : P.coeff 2 = h 2 := by
          simp only [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.sum_ite_eq', Finset.mem_range,hn,if_true]
        change P.coeff 2 = _ at h2
        rw [p2,Polynomial.coeff_C_mul,hc] at h2
        change (N.choose 2:ℝ) * (∫ y : Vec (d+1), (y i)^2 * (y 0)^(N-2) ∂σ) = _ at h2
        rw [show N-2=2*n by dsimp [N]; omega] at h2
        change q * B i = A N * (↑(n+1) : ℝ) at h2
        rw [Nat.cast_add,Nat.cast_one,mul_comm (A N)] at h2
        exact h2
      have self : B 0 = A N := by
        unfold B A N
        apply integral_congr_ae
        filter_upwards with y
        rw [← pow_add]; congr 1 <;> omega
      have sumB : ∑ i, B i = A (2*n) := by
        rw [show (∑ i, B i) = ∫ y : Vec (d+1), ∑ i, (y i)^2*(y 0)^(2*n) ∂σ from
          (integral_finsetSum Finset.univ (fun i _ => crossint i 2 (2*n))).symm]
        apply integral_congr_ae
        filter_upwards [hs] with y hy
        rw [← Finset.sum_mul,← EuclideanSpace.real_norm_sq_eq,hy]
        simp
      have each (i : Fin (d+1)) : q*B i = (n+1:ℝ)*A N + (if i=0 then (q-(n+1))*A N else 0) := by
        by_cases hi : i=0
        · subst i; rw [self]; simp; ring
        · simp [hi,comp i hi]
      have total := congrArg (fun r => q*r) sumB
      simp only [Finset.mul_sum,each,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at total
      have hq : q = (n+1:ℝ)*(2*n+1) := by
        have he := Nat.add_one_mul_choose_eq (2*n+1) 1
        rw [Nat.choose_one_right] at he
        have he' : ((2*n+1+1:ℕ):ℝ)*((2*n+1:ℕ):ℝ) = q*2 := by
          change _ = (((2*n+1+1).choose (1+1):ℕ):ℝ) * ((1+1:ℕ):ℝ)
          exact_mod_cast he
        push_cast at he'
        linarith only [he']
      rw [hq] at total
      push_cast at total
      apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
      dsimp [N] at total
      linarith only [total]
    let α := ((d:ℝ)+1)/2
    have hα : 0 < α := by dsimp [α]; positivity
    have moments (n : ℕ) : A (2*n) = ((2*n).factorial : ℝ) /
        (4^n * (ascPochhammer ℝ n).eval α * (n.factorial:ℝ)) := by
      induction n with
      | zero => simp [A]
      | succ n ih =>
        have hn : 0 < (d:ℝ)+2*n+1 := by positivity
        have hrec :=  (eq_div_iff hn.ne').mpr (show A (2*n+2)*((d:ℝ)+2*n+1) = (2*n+1)*A (2*n) by rw [mul_comm]; exact recMom n)
        rw [show 2*(n+1) = 2*n+2 by omega, hrec, ih, ascPochhammer_succ_eval,pow_succ,
          Nat.factorial_succ (2*n+1),Nat.factorial_succ (2*n),Nat.factorial_succ n]
        push_cast
        have hp := ascPochhammer_pos n α hα
        have ha : 0 < α+n := by positivity
        field_simp
        dsimp [α]
        ring
    let F (n : ℕ) (y : Vec (d+1)) := (2*t*y 0)^n/(n.factorial:ℝ)
    have fbd (n : ℕ) : ∀ᵐ y ∂σ, ‖F n y‖ ≤ (2*t)^n/(n.factorial:ℝ) := by
      filter_upwards [hs] with y hy
      change |(2*t*y 0)^n/(n.factorial:ℝ)| ≤ _
      rw [abs_div,abs_of_pos (show (0:ℝ) < n.factorial by positivity),abs_pow,abs_mul,abs_of_pos (show 0 < 2*t by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa using mul_le_mul_of_nonneg_left (coord 0 y hy) (by positivity : 0 ≤ 2*t)
    have fi (n : ℕ) : Integrable (F n) σ := by
      refine Integrable.of_bound ?_ _ (fbd n)
      unfold F
      fun_prop
    have sumF : Summable (fun n => ∫ y, ‖F n y‖ ∂σ) :=
      Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
        simpa using integral_mono_ae (fi n).norm (integrable_const (μ := σ) _) (fbd n)) (Real.summable_pow_div_factorial _)
    have term (n : ℕ) : ∫ y, F n y ∂σ = (2*t)^n * A n / n.factorial := by
      simp only [F,A,mul_pow,integral_div,integral_const_mul]
    have evenTerm (n : ℕ) : (2*t)^(2*n)*A (2*n)/(2*n).factorial = H α n := by
      rw [moments,pow_mul,show (2*t)^2 = 4*z by dsimp [z];ring,mul_pow]
      unfold H
      have hp := ascPochhammer_pos n α hα
      field_simp
    have avgExp : ∫ y : Vec (d+1), Real.exp (2*t*y 0) ∂σ = hyp0F1 α z := by
      let f (n : ℕ) := ∫ y, F n y ∂σ
      have hsum : HasSum f (∫ y : Vec (d+1), Real.exp (2*t*y 0) ∂σ) := by
        have h := hasSum_integral_of_summable_integral_norm fi sumF
        have he : (∫ y, (∑' n, F n y) ∂σ) = ∫ y : Vec (d+1), Real.exp (2*t*y 0) ∂σ := by
          apply integral_congr_ae
          filter_upwards with y
          simpa only [F,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (2*t*y 0)).tsum_eq
        rw [← he]
        exact h
      have ev : ∀ n, f (2*n) = H α n := fun n => (term _).trans (evenTerm n)
      have od : ∀ n, f (2*n+1) = 0 := fun n => by simp only [f,term,odd,mul_zero,zero_div]
      have he : HasSum (fun n => f (2*n)) (hyp0F1 α z) := by
        change HasSum (fun n => f (2*n)) (∑' n, H α n)
        simpa only [ev] using (summ hα).hasSum
      have ho : HasSum (fun n => f (2*n+1)) 0 := by simp only [od]; exact hasSum_zero
      apply hsum.unique
      simpa only [add_zero] using he.even_add_odd ho
    let c := energy (gaussKernel t) σ σ
    have cp (x : Vec (d+1)) (hx : ‖x‖ = 1) :
        (∫ y, gaussKernel t x y ∂σ) = Real.exp (-2*t)*hyp0F1 α z := by
      rw [pot x (e 0) (hx.trans (en 0).symm), ← avgExp,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hs] with y hy
      rw [gaussKernel, ← Real.exp_add,norm_sub_sq_real,en,hy,es]
      congr 1
      ring
    have closed : c = Real.exp (-2*t)*hyp0F1 α z := by
      calc
        _ = ∫ _ : Vec (d+1), Real.exp (-2*t)*hyp0F1 α z ∂σ := integral_congr_ae (hs.mono cp)
        _ = _ := by simp
    exact ⟨closed,minimum⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let μ := pdata.map f
  have hμ : IsSphereProb μ := by
    constructor
    · exact Measure.isProbabilityMeasure_map hf.1.aemeasurable
    · unfold μ
      rw [Measure.map_apply hf.1 Metric.isClosed_sphere.measurableSet.compl]
      have he : f ⁻¹' (Metric.sphere 0 1)ᶜ = ∅ := by ext x; simp [Metric.mem_sphere,hf.2]
      rw [he,measure_empty]
  have he : uniformLoss pdata f t = Real.log (energy (gaussKernel t) μ μ) := by
    haveI := hμ.1
    have km : Measurable (fun p : Vec (d+1) × Vec (d+1) => gaussKernel t p.1 p.2) := by unfold gaussKernel; fun_prop
    have pm := (km.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    unfold uniformLoss energy
    rw [integral_map hf.1.aemeasurable pm.aestronglyMeasurable]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    rw [integral_map hf.1.aemeasurable (by unfold gaussKernel; fun_prop)]
  let c := energy (gaussKernel t) (sphereUnif (d+1)) (sphereUnif (d+1))
  have hh := numeric d
  have hp' : 0 < hyp0F1 (((d:ℝ)+1)/2) z := lt_of_lt_of_le zero_lt_one (hypBounds _ (by positivity)).1
  have hc : 0 < c := by dsimp only [c]; rw [hh.1]; exact mul_pos (Real.exp_pos _) hp'
  have le := (hh.2 μ hμ).1
  have hcLog : Real.log c = -2*t + Real.log (hyp0F1 (((d+1:ℕ):ℝ)/2) z) := by
    rw [show c = _ from hh.1,Real.log_mul (Real.exp_pos _).ne' hp'.ne',Real.log_exp,Nat.cast_succ]
  refine ⟨?_,upper,?_,endpoint,anti,dimLimit⟩
  · rw [← hcLog,he]
    exact Real.log_le_log hc le
  · rw [← hcLog,he,Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (hc.trans_le le)) (Set.mem_Ioi.mpr hc)]
    exact ⟨(hh.2 μ hμ).2,fun h => congrArg (fun ν => energy (gaussKernel t) ν ν) h⟩

end AlignmentUniformity
