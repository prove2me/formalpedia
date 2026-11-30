-- Prove2me | Definitions.hex_61.hex_6a.Def_EthierKurtz_gp_support_D
-- name    : EthierKurtz_gp_support_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:33:37.939105+00:00
-- url     : https://prove2.me/theorems/616ae40d-110a-4cd5-aeb9-c385d15550df
-- title:
--   Gaussian potentials IV: L² bound, Calderón–Zygmund step and the final estimates
-- statement:
--   Support library (part 4 of 4) for the Gaussian potential estimates of Stroock–Varadhan, Chapter 7, §7.1.
--
--   It proves the uniform $L^2$ bound $\|K_\eta f\|_{L^2}\le \frac 2c\|f\|_{L^2}$; the representation of $K_\eta h$ as a truncated resolvent of $\partial_e\partial_{e'}h$ and its convergence to $\partial_e\partial_{e'}U_\lambda h$ as $\eta\to0$; and, assuming the parabolic Calderón–Zygmund theorem as a hypothesis (the proposition `PCZStmt`, which is the statement of the platform theorem `EthierKurtz.parabolic_calderon_zygmund`), the three estimates with $p=d+2$:
--   $$\sup|U_\lambda h|\le C_0\|h\|_{L^p},\qquad \|\nabla_xU_\lambda h\|_{L^p}\le\frac{C_1}{\sqrt\lambda}\|h\|_{L^p},\qquad \|D^2_xU_\lambda h\|_{L^p}\le C_2\|h\|_{L^p}.$$
--   The final theorem `EthierKurtz.AN.main` is the statement of `EthierKurtz.gaussian_potential_estimates` with `PCZStmt` as an extra hypothesis. Sorry-free.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, §7.1 (the operator G_λ for coefficients a(t) independent of x and its L^p estimates; Calderón–Zygmund estimates of the Appendix); Krylov, Lectures on Elliptic and Parabolic Equations in Sobolev Spaces (AMS GSM 96, 2008), Ch. 4.

import Definitions.hex_dc.hex_5f.Def_EthierKurtz_gp_support_C
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal FourierTransform
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma hcs_slice {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hψ : HasCompactSupport ψ) (t : ℝ) :
    HasCompactSupport (fun x : EuclideanSpace ℝ (Fin d) => ψ (t, x)) := by
  refine HasCompactSupport.intro (hψ.image continuous_snd) fun x hx => ?_
  by_contra h
  exact hx ⟨(t, x), subset_tsupport _ h, rfl⟩
lemma enorm_T_le {K : ℝ × E → ℝ × E → ℝ} {R0 : ℝ≥0∞} (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ R0)
    {f : ℝ × E → ℝ} {Mf : ℝ} (hMf : ∀ w, |f w| ≤ Mf) (z : ℝ × E) :
    ∫⁻ w, ‖K z w * f w‖ₑ ≤ R0 * ENNReal.ofReal Mf := by
  calc ∫⁻ w, ‖K z w * f w‖ₑ ≤ ∫⁻ w, ‖K z w‖ₑ * ENNReal.ofReal Mf := by
        refine lintegral_mono fun w => ?_
        rw [enorm_mul, Real.enorm_eq_ofReal_abs (f w)]
        gcongr; exact hMf w
    _ = (∫⁻ w, ‖K z w‖ₑ) * ENNReal.ofReal Mf := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ R0 * ENNReal.ofReal Mf := by gcongr; exact hrow z
lemma fub_T {K : ℝ × E → ℝ × E → ℝ} (hK : Measurable (Function.uncurry K)) {R0 : ℝ≥0∞}
    (hR0 : R0 ≠ ⊤) (hrow : ∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ R0) {f ψ : ℝ × E → ℝ} (hfm : Measurable f)
    {Mf : ℝ} (hMf : ∀ w, |f w| ≤ Mf) (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    ∫ z, (∫ w, K z w * f w) * ψ z =
      ∫ t, ∫ s, ∫ x, ψ (t, x) * ∫ y, K (t, x) (s, y) * f (s, y) := by
  have hC : R0 * ENNReal.ofReal Mf ≠ ⊤ := ENNReal.mul_ne_top hR0 ENNReal.ofReal_ne_top
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hψs
  have hKf : ∀ z, Integrable (fun w => K z w * f w) := fun z =>
    ⟨((hK.comp measurable_prodMk_left).mul hfm).aestronglyMeasurable,
      (enorm_T_le hrow hMf z).trans_lt (lt_top_iff_ne_top.2 hC)⟩
  have hT := aesm_T volume hK hfm.aestronglyMeasurable
  have h1 : Integrable (fun z => (∫ w, K z w * f w) * ψ z) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    refine ⟨hT.mul hψi.1, ?_⟩
    show ∫⁻ z, ‖(∫ w, K z w * f w) * ψ z‖ₑ < ⊤
    calc ∫⁻ z, ‖(∫ w, K z w * f w) * ψ z‖ₑ ≤ ∫⁻ z, (R0 * ENNReal.ofReal Mf) * ‖ψ z‖ₑ := by
          refine lintegral_mono fun z => ?_
          rw [enorm_mul]
          gcongr
          exact (enorm_integral_le_lintegral_enorm _).trans (enorm_T_le hrow hMf z)
      _ < ⊤ := by
          rw [lintegral_const_mul' _ _ hC]
          exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hC) hψi.2
  refine (integral_prod _ h1).trans ?_
  congr 1; funext t
  have hψt : Integrable (fun x => ψ (t, x)) :=
    (hψ.comp (by fun_prop)).integrable_of_hasCompactSupport (hcs_slice hψs t)
  have e1 : ∀ x, (∫ w, K (t, x) w * f w) * ψ (t, x) =
      ∫ s, ψ (t, x) * ∫ y, K (t, x) (s, y) * f (s, y) := by
    intro x
    rw [show (∫ w, K (t, x) w * f w) = ∫ s, ∫ y, K (t, x) (s, y) * f (s, y) from
      integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
      (fun w : ℝ × E => K (t, x) w * f w) (hKf (t, x)), mul_comm, ← integral_const_mul]
  simp_rw [e1]
  set H : (E × ℝ) × E → ℝ := fun q => K (t, q.1.1) (q.1.2, q.2) * f (q.1.2, q.2)
  have hH : Measurable H := (hK.comp (f := fun q : (E × ℝ) × E => ((t, q.1.1), (q.1.2, q.2)))
    (by fun_prop)).mul (hfm.comp (by fun_prop))
  have hG : Integrable (Function.uncurry fun x s => ψ (t, x) * ∫ y, K (t, x) (s, y) * f (s, y))
      (volume.prod volume) := by
    refine ⟨((hψ.comp (f := fun p : E × ℝ => (t, p.1)) (by fun_prop)).aestronglyMeasurable).mul
      (hH.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖ψ (t, p.1) * ∫ y, K (t, p.1) (p.2, y) * f (p.2, y)‖ₑ ∂(volume.prod volume) < ⊤
    refine (lintegral_prod_le _).trans_lt ?_
    calc ∫⁻ x, ∫⁻ s, ‖ψ (t, x) * ∫ y, K (t, x) (s, y) * f (s, y)‖ₑ
        ≤ ∫⁻ x, ‖ψ (t, x)‖ₑ * (R0 * ENNReal.ofReal Mf) := by
          refine lintegral_mono fun x => ?_
          simp_rw [enorm_mul]
          rw [lintegral_const_mul' _ _ enorm_ne_top]
          gcongr
          calc ∫⁻ s, ‖∫ y, K (t, x) (s, y) * f (s, y)‖ₑ
              ≤ ∫⁻ s, ∫⁻ y, ‖K (t, x) (s, y) * f (s, y)‖ₑ :=
                lintegral_mono fun s => enorm_integral_le_lintegral_enorm _
            _ = ∫⁻ w, ‖K (t, x) w * f w‖ₑ :=
                (lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
                  (fun w : ℝ × E => ‖K (t, x) w * f w‖ₑ)
                  (((hK.comp measurable_prodMk_left).mul hfm).enorm.aemeasurable)).symm
            _ ≤ _ := enorm_T_le hrow hMf (t, x)
      _ < ⊤ := by
          rw [lintegral_mul_const' _ _ hC]
          exact ENNReal.mul_lt_top hψt.2 (lt_top_iff_ne_top.2 hC)
  exact integral_integral_swap hG
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma slice_smooth {f : ℝ × E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (s : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : E => f (s, y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)
lemma inner_Kη (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam η : ℝ} (hη : 0 ≤ η) {f ψ : ℝ × E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (t s : ℝ) :
    ∫ x, ψ (t, x) * ∫ y, Kη a₀ c lam η e e' (t, x) (s, y) * f (s, y) =
      (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        ∫ x, ψ (t, x) * Pg (Aint a₀ t s) (fun y => fderiv ℝ (fderiv ℝ (fun y => f (s, y))) y e e') x := by
  by_cases h : η < s - t
  · rw [if_pos h, ← integral_const_mul]
    congr 1; funext x
    have hts : t < s := by linarith
    obtain ⟨d1, d2, c2, S, S₁, S₂, hS, hS₁, hS₂⟩ := test_bounds (slice_smooth hf s) (hcs_slice hfs s)
    have hi : Integrable (fun y : E => f (s, y)) :=
      (slice_smooth hf s).continuous.integrable_of_hasCompactSupport (hcs_slice hfs s)
    have e1 : ∫ y, Kη a₀ c lam η e e' (t, x) (s, y) * f (s, y) =
        Real.exp (-lam * (s - t)) * ∫ u, kern a₀ c e e' t s u * f (s, x + u) := by
      rw [← integral_const_mul, ← integral_add_right_eq_self _ x]
      congr 1; funext u
      simp only [Kη, if_pos h, add_sub_cancel_right]
      rw [add_comm u x]; ring
    rw [e1, kern_repr ha hc he he' hts d1 d2 c2 hS hS₁ hS₂ hi x]
    ring
  · rw [if_neg h, zero_mul]
    have : ∀ x y, Kη a₀ c lam η e e' (t, x) (s, y) = 0 := fun x y => by simp [Kη, h]
    simp [this]
lemma eLpNorm_sq_prod {g : ℝ × E → ℝ} (hg : Measurable g) :
    eLpNorm g 2 volume ^ 2 = ∫⁻ t, ∫⁻ x, ‖g (t, x)‖ₑ ^ 2 := by
  rw [eLpNorm_two_eq, ← ENNReal.rpow_two, ennreal_sqrt_sq]
  simp_rw [ENNReal.rpow_two]
  exact lintegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
    (fun z => ‖g z‖ₑ ^ 2) (hg.enorm.pow_const 2).aemeasurable
lemma meas_fourier_slice {g : ℝ × E → ℝ} (hg : Continuous g) (sgn : ℝ) :
    Measurable (fun p : ℝ × E => ‖𝓕 (fun x => (g (p.1, x) : ℂ)) (sgn • p.2)‖ₑ) := by
  have e : (fun p : ℝ × E => 𝓕 (fun x => (g (p.1, x) : ℂ)) (sgn • p.2)) =
      fun p => ∫ v, ec (-⟪v, sgn • p.2⟫) * (g (p.1, v) : ℂ) := by
    funext p; exact fourier_ec _ _
  have hc : Continuous (fun q : (ℝ × E) × E => ec (-⟪q.2, sgn • q.1.2⟫) * (g (q.1.1, q.2) : ℂ)) :=
    (continuous_ec.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp (hg.comp (by fun_prop)))
  have hm : Measurable (fun p : ℝ × E => 𝓕 (fun x => (g (p.1, x) : ℂ)) (sgn • p.2)) := by
    rw [e]; exact (hc.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact hm.enorm
lemma L2b (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) {f ψ : ℝ × E → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ) :
    ‖∫ z, (∫ w, Kη a₀ c lam η e e' z w * f w) * ψ z‖ₑ ≤
      ENNReal.ofReal (1 / c) * (eLpNorm ψ 2 volume ^ 2 + eLpNorm f 2 volume ^ 2) := by
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfs
  have hrow := Kη_row ha hc he he' hlam hη
  rw [fub_T (Kη_meas ha hc he he' lam hη.le)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hrow hf.continuous.measurable
    (fun w => by simpa [Real.norm_eq_abs] using hMf w) hψ.continuous hψs]
  simp_rw [inner_Kη ha hc he he' hη.le hf hfs]
  set X : ℝ → E → ℝ≥0∞ := fun t ξ => ‖𝓕 (fun x => (ψ (t, x) : ℂ)) (-ξ)‖ₑ
  set Y : ℝ → E → ℝ≥0∞ := fun s ξ => ‖𝓕 (fun x => (f (s, x) : ℂ)) ξ‖ₑ
  have mX : Measurable (Function.uncurry X) := by
    have := meas_fourier_slice hψ.continuous (-1)
    simpa [X, Function.uncurry_def, neg_one_smul] using this
  have mY : Measurable (Function.uncurry Y) := by
    have := meas_fourier_slice hf.continuous 1
    simpa [Y, Function.uncurry_def] using this
  have pt : ∀ t s, ‖(if η < s - t then Real.exp (-lam * (s - t)) else 0) *
      ∫ x, ψ (t, x) * Pg (Aint a₀ t s)
        (fun y => fderiv ℝ (fderiv ℝ (fun y => f (s, y))) y e e') x‖ₑ ≤
      ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        ∫⁻ ξ, X t ξ * kk c (s - t) ξ * Y s ξ := by
    intro t s
    rw [enorm_mul, Real.enorm_eq_ofReal (by split_ifs <;> positivity)]
    by_cases h : η < s - t
    · gcongr
      have hts : t < s := by linarith
      refine (B_bound (Aint_psd ha hc.le hts.le) (slice_smooth hf s) (hcs_slice hfs s)
        (slice_smooth hψ t) (hcs_slice hψs t) he he').trans (lintegral_mono fun ξ => ?_)
      simp only [X, Y, kk, if_pos (sub_pos.2 hts)]
      gcongr
      have := Aint_lower ha hts.le ξ
      exact this
    · simp [h]
  calc _ ≤ ∫⁻ t, ‖∫ s, (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        ∫ x, ψ (t, x) * Pg (Aint a₀ t s)
          (fun y => fderiv ℝ (fderiv ℝ (fun y => f (s, y))) y e e') x‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ t, ∫⁻ s, ENNReal.ofReal (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        ∫⁻ ξ, X t ξ * kk c (s - t) ξ * Y s ξ :=
        lintegral_mono fun t => (enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun s => pt t s)
    _ ≤ ENNReal.ofReal (1 / c) * ((∫⁻ t, ∫⁻ ξ, X t ξ ^ 2) + ∫⁻ s, ∫⁻ ξ, Y s ξ ^ 2) :=
        stepC hc hη.le hlam.le X Y mX mY
    _ = _ := by
        congr 2
        · rw [eLpNorm_sq_prod hψ.continuous.measurable]
          congr 1; funext t
          exact plancherel_slice_neg (slice_smooth hψ t) (hcs_slice hψs t)
        · rw [eLpNorm_sq_prod hf.continuous.measurable]
          congr 1; funext s
          exact plancherel_slice (slice_smooth hf s) (hcs_slice hfs s)
lemma dense_cc {f : ℝ × E → ℝ} (hf : MemLp f 2 volume) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ g, (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g) ∧ MemLp g 2 volume ∧
      eLpNorm (f - g) 2 volume ≤ ε := by
  set ε' : ℝ := if ε = ⊤ then 1 else ε.toReal
  have hε' : 0 < ε' := by
    simp only [ε']; split_ifs with h
    · norm_num
    · exact ENNReal.toReal_pos hε.ne' h
  have hle : ENNReal.ofReal ε' ≤ ε := by
    simp only [ε']; split_ifs with h
    · simp [h]
    · rw [ENNReal.ofReal_toReal h]
  obtain ⟨g, hg1, hg2, hg3⟩ := hf.exist_eLpNorm_sub_le (by norm_num) (by norm_num) hε'
  exact ⟨g, ⟨hg2, hg1⟩, hg2.continuous.memLp_of_hasCompactSupport hg1, hg3.trans hle⟩
lemma Kη_bilin (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) {f ψ : ℝ × E → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψs : HasCompactSupport ψ) :
    ‖∫ z, (∫ w, Kη a₀ c lam η e e' z w * f w) * ψ z‖ₑ ≤
      ENNReal.ofReal (2 / c) * eLpNorm f 2 volume * eLpNorm ψ 2 volume := by
  have hF : eLpNorm f 2 volume ≠ ⊤ :=
    (hf.continuous.memLp_of_hasCompactSupport hfs).eLpNorm_ne_top
  have hΨ : eLpNorm ψ 2 volume ≠ ⊤ :=
    (hψ.continuous.memLp_of_hasCompactSupport hψs).eLpNorm_ne_top
  have key := scale_amgm (x := ‖∫ z, (∫ w, Kη a₀ c lam η e e' z w * f w) * ψ z‖ₑ)
    (a := ENNReal.ofReal (1 / c)) hF hΨ ENNReal.ofReal_ne_top (fun θ hθ => by
      have h := L2b ha hc he he' hlam hη (f := fun w => θ * f w) (ψ := fun z => θ⁻¹ * ψ z)
        (contDiff_const.mul hf) (hfs.mul_left) (contDiff_const.mul hψ) (hψs.mul_left)
      have e1 : (fun z => (∫ w, Kη a₀ c lam η e e' z w * (θ * f w)) * (θ⁻¹ * ψ z)) =
          fun z => (∫ w, Kη a₀ c lam η e e' z w * f w) * ψ z := by
        funext z
        rw [show (fun w => Kη a₀ c lam η e e' z w * (θ * f w)) =
          fun w => θ * (Kη a₀ c lam η e e' z w * f w) by funext w; ring, integral_const_mul]
        field_simp
      rw [e1] at h
      have n1 : eLpNorm (fun z => θ⁻¹ * ψ z) 2 volume = ENNReal.ofReal θ⁻¹ * eLpNorm ψ 2 volume := by
        rw [show (fun z => θ⁻¹ * ψ z) = θ⁻¹ • ψ from rfl, eLpNorm_const_smul,
          Real.enorm_eq_ofReal (inv_pos.2 hθ).le]
      have n2 : eLpNorm (fun w => θ * f w) 2 volume = ENNReal.ofReal θ * eLpNorm f 2 volume := by
        rw [show (fun w => θ * f w) = θ • f from rfl, eLpNorm_const_smul,
          Real.enorm_eq_ofReal hθ.le]
      rw [n1, n2, mul_pow, mul_pow, add_comm] at h
      exact h)
  refine key.trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / c) = ENNReal.ofReal (2 / c) by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring]
lemma Kη_L2 (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) (f : ℝ × E → ℝ) (hf : MemLp f 2 volume) :
    eLpNorm (fun z => ∫ w, Kη a₀ c lam η e e' z w * f w) 2 volume ≤
      ENNReal.ofReal (2 / c) * eLpNorm f 2 volume := by
  have hK := Kη_meas ha hc he he' lam hη.le
  have hB₀ : ENNReal.ofReal (1 / lam) * ENNReal.ofReal (2 * (mom d 2 + 1) / (c * η)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hrow := Kη_row ha hc he he' hlam hη
  have hcol := Kη_col ha hc he he' hlam hη
  refine L2_of_dense volume hK hB₀ hrow hcol
    (fun g => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ HasCompactSupport g) ENNReal.ofReal_ne_top
    (fun g hPg hg => ?_) (fun f hf ε hε => dense_cc hf ε hε) hf
  have hTg : MemLp (fun z => ∫ w, Kη a₀ c lam η e e' z w * g w) 2 volume :=
    ⟨aesm_T volume hK hg.1, (schur_eLpNorm volume hK hrow hcol hg.1.aemeasurable).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hB₀) hg.eLpNorm_lt_top)⟩
  refine L2_dual volume hTg (fun ψ => ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ)
    (fun ε hε => dense_cc hTg ε hε) (fun ψ hPψ _ => ?_)
  exact Kη_bilin ha hc he he' hlam hη hPg.1 hPg.2 hPψ.1 hPψ.2
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def PCZStmt : Prop :=
  ∀ (d : ℕ) (p : ℝ) (_ : 1 < p) (B₁ B₂ : ℝ≥0),
    ∃ C : ℝ≥0, ∀ K : ℝ × EuclideanSpace ℝ (Fin d) → ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      Measurable (Function.uncurry K) →
      (∃ B₀ : ℝ≥0∞, B₀ ≠ ∞ ∧ (∀ z, ∫⁻ w, ‖K z w‖ₑ ≤ B₀) ∧ ∀ w, ∫⁻ z, ‖K z w‖ₑ ≤ B₀) →
      (∀ (w₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ w : ℝ × EuclideanSpace ℝ (Fin d),
          |w.1 - w₀.1| ≤ r ^ 2 → (∀ i, |w.2 i - w₀.2 i| ≤ r) →
          ∫⁻ z in {z : ℝ × EuclideanSpace ℝ (Fin d) |
              4 * r ^ 2 < |z.1 - w₀.1| ∨ ∃ i, 2 * r < |z.2 i - w₀.2 i|},
            ‖K z w - K z w₀‖ₑ ≤ B₁) →
      (∀ (z₀ : ℝ × EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          |z.1 - z₀.1| ≤ r ^ 2 → (∀ i, |z.2 i - z₀.2 i| ≤ r) →
          ∫⁻ w in {w : ℝ × EuclideanSpace ℝ (Fin d) |
              4 * r ^ 2 < |w.1 - z₀.1| ∨ ∃ i, 2 * r < |w.2 i - z₀.2 i|},
            ‖K z w - K z₀ w‖ₑ ≤ B₁) →
      (∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 volume →
        eLpNorm (fun z => ∫ w, K z w * f w) 2 volume ≤ B₂ * eLpNorm f 2 volume) →
      ∀ f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, MemLp f (ENNReal.ofReal p) volume →
        eLpNorm (fun z => ∫ w, K z w * f w) (ENNReal.ofReal p) volume ≤
          C * eLpNorm f (ENNReal.ofReal p) volume
lemma Kη_Lp (hP : PCZStmt) (c M : ℝ) (hc : 0 < c) : ∃ C : ℝ≥0, ∀ a₀ : ℝ → E →L[ℝ] E, GoodCoef c M a₀ →
    ∀ lam : ℝ, 0 < lam → ∀ η : ℝ, 0 < η → ∀ e e' : E, ‖e‖ ≤ 1 → ‖e'‖ ≤ 1 →
    ∀ f : ℝ × E → ℝ, MemLp f (ENNReal.ofReal ((d : ℝ) + 2)) volume →
      eLpNorm (fun z => ∫ w, Kη a₀ c lam η e e' z w * f w) (ENNReal.ofReal ((d : ℝ) + 2)) volume ≤
        C * eLpNorm f (ENNReal.ofReal ((d : ℝ) + 2)) volume := by
  obtain ⟨C, hC⟩ := hP d ((d : ℝ) + 2)
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    (B1c d (kA1 (d := d) c) (kA2 (d := d) c M) (kA3 (d := d) c) (kA4 (d := d) c M)).toNNReal
    (2 / c).toNNReal
  refine ⟨C, fun a₀ ha lam hlam η hη e e' he he' f hf => ?_⟩
  obtain ⟨k1, k2, k3, k4⟩ := kA_nonneg ha hc
  refine hC (Kη a₀ c lam η e e') (Kη_meas ha hc he he' lam hη.le)
    ⟨_, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      Kη_row ha hc he he' hlam hη, Kη_col ha hc he he' hlam hη⟩ ?_ ?_ ?_ f hf
  · intro w₀ r hr w hw1 hw2
    rw [Kη_eq_KK]
    exact H2_gen (kern_KB ha hc he he') k1 k2 k3 k4 hlam.le hη.le w₀ r hr w hw1 hw2
  · intro z₀ r hr z hz1 hz2
    rw [Kη_eq_KK]
    exact H3_gen (kern_KB ha hc he he') (kern_Tt ha hc he he') k1 k2 k3 k4 hlam.le hη.le
      z₀ r hr z hz1 hz2
  · intro g hg
    exact Kη_L2 ha hc he he' hlam hη g hg
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma Dy2_eq {h : ℝ × E → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h)
    (s : ℝ) (y : E) : fderiv ℝ (fderiv ℝ (fun y => h (s, y))) y = Dy (Dy h) (s, y) := by
  have e1 : fderiv ℝ (fun y => h (s, y)) = fun y => Dy h (s, y) :=
    funext fun y => (hasFDerivAt_slice (h1.differentiable (by simp)) s y).fderiv
  rw [e1]
  exact (hasFDerivAt_slice ((Dy_scs h1 h2).1.differentiable (by simp)) s y).fderiv
lemma G_scs {h : ℝ × E → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h)
    (e e' : E) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => Dy (Dy h) p e e') ∧
      HasCompactSupport (fun p => Dy (Dy h) p e e') := by
  have k := Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  exact ⟨(k.1.clm_apply contDiff_const).clm_apply contDiff_const,
    k.2.comp_left (g := fun L : E →L[ℝ] E →L[ℝ] ℝ => L e e') (by simp)⟩
lemma inner_pt (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam η : ℝ} (hη : 0 ≤ η) {f : ℝ × E → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (t s : ℝ) (x : E) :
    ∫ y, Kη a₀ c lam η e e' (t, x) (s, y) * f (s, y) =
      (if η < s - t then Real.exp (-lam * (s - t)) else 0) *
        Pg (Aint a₀ t s) (fun y => Dy (Dy f) (s, y) e e') x := by
  by_cases h : η < s - t
  · rw [if_pos h]
    have hts : t < s := by linarith
    obtain ⟨d1, d2, c2, S, S₁, S₂, hS, hS₁, hS₂⟩ := test_bounds (slice_smooth hf s) (hcs_slice hfs s)
    have hi : Integrable (fun y : E => f (s, y)) :=
      (slice_smooth hf s).continuous.integrable_of_hasCompactSupport (hcs_slice hfs s)
    have e1 : ∫ y, Kη a₀ c lam η e e' (t, x) (s, y) * f (s, y) =
        Real.exp (-lam * (s - t)) * ∫ u, kern a₀ c e e' t s u * f (s, x + u) := by
      rw [← integral_const_mul, ← integral_add_right_eq_self _ x]
      congr 1; funext u
      simp only [Kη, if_pos h, add_sub_cancel_right]
      rw [add_comm u x]; ring
    rw [e1, kern_repr ha hc he he' hts d1 d2 c2 hS hS₁ hS₂ hi x]
    congr 2; funext y; rw [Dy2_eq hf hfs]
  · rw [if_neg h, zero_mul]
    have : ∀ y, Kη a₀ c lam η e e' (t, x) (s, y) = 0 := fun y => by simp [Kη, h]
    simp [this]
lemma T_repr (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) {f : ℝ × E → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hfs : HasCompactSupport f) (t : ℝ) (x : E) :
    ∫ w, Kη a₀ c lam η e e' (t, x) w * f w =
      ∫ τ in Set.Ioi η, Real.exp (-lam * τ) * J a₀ (fun p => Dy (Dy f) p e e') t τ x := by
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfs
  have hrow := Kη_row ha hc he he' hlam hη
  have hK := Kη_meas ha hc he he' lam hη.le
  have hint : Integrable (fun w => Kη a₀ c lam η e e' (t, x) w * f w) :=
    ⟨((hK.comp measurable_prodMk_left).mul hf.continuous.measurable).aestronglyMeasurable,
      (enorm_T_le hrow (fun w => (Real.norm_eq_abs _).symm.le.trans (hMf w)) (t, x)).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
          ENNReal.ofReal_lt_top)⟩
  rw [Measure.volume_eq_prod] at hint
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  simp_rw [inner_pt ha hc he he' hη.le hf hfs t _ x]
  rw [← integral_add_left_eq_self _ t, ← integral_indicator measurableSet_Ioi]
  congr 1; funext τ
  simp only [add_sub_cancel_left, Set.indicator, Set.mem_Ioi, J]
  split_ifs <;> simp
lemma U_apply2 (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam) {h : ℝ × E → ℝ}
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h) (t : ℝ) (x e e' : E) :
    U a₀ lam (Dy (Dy h)) t x e e' = U a₀ lam (fun p => Dy (Dy h) p e e') t x := by
  have k := Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  obtain ⟨L, S, hH⟩ := scs_lipbdd k.1 k.2
  have i1 := U_integrable ha hc hH hlam t x
  simp only [U]
  rw [ContinuousLinearMap.integral_apply i1, ContinuousLinearMap.integral_apply
    (i1.apply_continuousLinearMap e)]
  congr 1; funext τ
  simp only [smul_apply, J, Pg]
  have i2 : Integrable (fun w => Dy (Dy h) (t + τ, x + w)) (gm (Aint a₀ t (t + τ))) :=
    integrable_Pg (F := E →L[ℝ] E →L[ℝ] ℝ) (hH.cont.comp (by fun_prop :
    Continuous fun y : E => (t + τ, y))) (fun y => hH.2.2 (t + τ, y)) (Aint a₀ t (t + τ)) x
  rw [ContinuousLinearMap.integral_apply i2, ContinuousLinearMap.integral_apply
    (i2.apply_continuousLinearMap e)]
lemma D2_close {G : ℝ × E → ℝ} {L S : ℝ} (hH : LipBdd G L S) (ha : GoodCoef c M a₀) (hc : 0 ≤ c)
    {lam η : ℝ} (hlam : 0 < lam) (hη : 0 ≤ η) (t : ℝ) (x : E) :
    ‖U a₀ lam G t x - ∫ τ in Set.Ioi η, Real.exp (-lam * τ) * J a₀ G t τ x‖ ≤ S * η := by
  have i1 : IntegrableOn (fun τ => Real.exp (-lam * τ) * J a₀ G t τ x)
      (Set.Ioi 0) := U_integrable ha hc hH hlam t x
  simp only [U, smul_eq_mul]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hη, setIntegral_union Set.Ioc_disjoint_Ioi_same
    measurableSet_Ioi (i1.mono_set Set.Ioc_subset_Ioi_self) (i1.mono_set (Set.Ioi_subset_Ioi hη)),
    add_sub_cancel_right]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun τ hτ => ?_).trans
    (le_of_eq (by rw [Real.volume_real_Ioc_of_le hη, sub_zero]))
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have : Real.exp (-lam * τ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hτ.1])
  calc Real.exp (-lam * τ) * ‖J a₀ G t τ x‖ ≤ 1 * S :=
        mul_le_mul this (J_norm_le hH t τ x) (norm_nonneg _) zero_le_one
    _ = S := one_mul S
lemma D2_Lp (ha : GoodCoef c M a₀) (hc : 0 < c) {e e' : E} (he : ‖e‖ ≤ 1) (he' : ‖e'‖ ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) {h : ℝ × E → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (h2 : HasCompactSupport h) (q : ℝ≥0∞) (B : ℝ≥0∞)
    (hB : ∀ η : ℝ, 0 < η → eLpNorm (fun z => ∫ w, Kη a₀ c lam η e e' z w * h w) q volume ≤ B) :
    eLpNorm (fun z : ℝ × E => U a₀ lam (Dy (Dy h)) z.1 z.2 e e') q volume ≤ B := by
  obtain ⟨L, S, hG⟩ := scs_lipbdd (G_scs h1 h2 e e').1 (G_scs h1 h2 e e').2
  have hη : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : ∀ z : ℝ × E, Filter.Tendsto
      (fun n : ℕ => ∫ w, Kη a₀ c lam (1 / ((n : ℝ) + 1)) e e' z w * h w) Filter.atTop
      (nhds (U a₀ lam (Dy (Dy h)) z.1 z.2 e e')) := by
    rintro ⟨t, x⟩
    rw [U_apply2 ha hc.le hlam h1 h2, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun n : ℕ => S * (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul S
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [T_repr ha hc he he' hlam (hη n) h1 h2 t x, norm_sub_rev]
    exact D2_close hG ha hc.le hlam (hη n).le t x
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => aesm_T volume
    (Kη_meas ha hc he he' lam (hη n).le) h1.continuous.aestronglyMeasurable) _
    (Filter.Eventually.of_forall hlim)).trans ?_
  exact Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => hB _ (hη n))
lemma decomp_E (x : E) : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
lemma norm_bilin_le (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖B‖ ≤ ∑ i, ∑ j, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| := by
  have hS : 0 ≤ ∑ i, ∑ j, |B (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun x => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  have e1 : B x y = ∑ i, ∑ j, x i * y j *
      B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [decomp_E x, decomp_E y]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, x i * y j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      ≤ ∑ i, ∑ j, ‖x‖ * ‖y‖ * |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            have hx : |x i| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
            have hy : |y j| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y j
            gcongr)
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
lemma D2_bound (hP : PCZStmt) (c M : ℝ) (hc : 0 < c) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ a₀ : ℝ → E →L[ℝ] E, GoodCoef c M a₀ →
    ∀ lam : ℝ, 0 < lam → ∀ h : ℝ × E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      HasCompactSupport h →
      eLpNorm (fun z : ℝ × E => U a₀ lam (Dy (Dy h)) z.1 z.2) (ENNReal.ofReal ((d : ℝ) + 2)) volume ≤
        ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 2)) volume := by
  obtain ⟨C, hC⟩ := Kη_Lp (d := d) hP c M hc
  refine ⟨(d : ℝ) * d * C, by positivity, fun a₀ ha lam hlam h h1 h2 => ?_⟩
  set q := ENNReal.ofReal ((d : ℝ) + 2)
  have hq : 1 ≤ q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hmem : MemLp h q volume := h1.continuous.memLp_of_hasCompactSupport h2
  set e : Fin d → E := fun i => EuclideanSpace.single i 1
  have he : ∀ i, ‖e i‖ ≤ 1 := fun i => by simp [e]
  set F : Fin d → Fin d → ℝ × E → ℝ := fun i j z => U a₀ lam (Dy (Dy h)) z.1 z.2 (e i) (e j)
  have k := Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  obtain ⟨L, S, hH⟩ := scs_lipbdd k.1 k.2
  have hcont := U_cont ha hc.le hH hlam
  have hF : ∀ i j, AEStronglyMeasurable (F i j) volume := fun i j =>
    ((hcont.clm_apply continuous_const).clm_apply continuous_const).aestronglyMeasurable
  have hFi : ∀ i j, eLpNorm (F i j) q volume ≤ C * eLpNorm h q volume := fun i j =>
    D2_Lp ha hc (he i) (he j) hlam h1 h2 q _ fun η hη =>
      hC a₀ ha lam hlam η hη (e i) (e j) (he i) (he j) h hmem
  calc eLpNorm (fun z : ℝ × E => U a₀ lam (Dy (Dy h)) z.1 z.2) q volume
      ≤ eLpNorm (∑ i, ∑ j, fun z => ‖F i j z‖) q volume := by
        refine eLpNorm_mono fun z => ?_
        simp only [Finset.sum_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)]
        exact norm_bilin_le _
    _ ≤ ∑ i, eLpNorm (∑ j, fun z => ‖F i j z‖) q volume :=
        eLpNorm_sum_le (fun i _ => Finset.aestronglyMeasurable_sum _ fun j _ => (hF i j).norm) hq
    _ ≤ ∑ i, ∑ j, eLpNorm (fun z => ‖F i j z‖) q volume :=
        Finset.sum_le_sum fun i _ => eLpNorm_sum_le (fun j _ => (hF i j).norm) hq
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (C : ℝ≥0∞) * eLpNorm h q volume :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [eLpNorm_norm]; exact hFi i j
    _ = ENNReal.ofReal ((d : ℝ) * d * C) * eLpNorm h q volume := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        simp [mul_assoc]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma lint_gamma {lam s : ℝ} (hlam : 0 < lam) (hs : -1 < s) :
    ∫⁻ τ in Set.Ioi (0 : ℝ), ENNReal.ofReal (τ ^ s * Real.exp (-(lam * τ))) =
      ENNReal.ofReal ((1 / lam) ^ (s + 1) * Real.Gamma (s + 1)) := by
  have hi : IntegrableOn (fun τ : ℝ => τ ^ s * Real.exp (-(lam * τ))) (Set.Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow hs one_pos hlam).congr_fun (fun τ _ => ?_)
      measurableSet_Ioi
    simp [Real.rpow_one, neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hi ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun τ (hτ : 0 < τ) => by positivity))]
  congr 1
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (by linarith) hlam
  simpa using this
lemma Dy_eq_fderiv {h : ℝ × E → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (s : ℝ) (y : E) :
    fderiv ℝ (fun y => h (s, y)) y = Dy h (s, y) :=
  (hasFDerivAt_slice (h1.differentiable (by simp)) s y).fderiv
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma J1_Lp (ha : GoodCoef c M a₀) (hc : 0 < c) {e : E} (he : ‖e‖ ≤ 1) {h : ℝ × E → ℝ}
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h) {p : ℝ} (hp : 1 < p)
    (t : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∫⁻ x, ‖J a₀ (fun q => Dy h q e) t τ x‖ₑ ^ p ≤
      ENNReal.ofReal (mom d 1 / Real.sqrt (c * τ)) ^ p * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p := by
  have hv : 0 < c * τ := mul_pos hc hτ
  have hB := Aint_sub_psd ha hc.le (show t ≤ t + τ by linarith) (v := c * τ) (by simp)
  have := Pg_D1_Lp hB hv he (slice_smooth h1 (t + τ)) (hcs_slice h2 (t + τ)) hp
  rw [sub_add_cancel] at this
  simp only [J]
  simp_rw [← Dy_eq_fderiv h1]
  exact this
noncomputable def wβ (d : ℕ) (c τ : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((mom d 1 + 1) / Real.sqrt (c * τ))
noncomputable def wa (d : ℕ) (c lam τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * τ)) * wβ d c τ
lemma wβ_meas (c : ℝ) : Measurable (wβ d c) := by
  unfold wβ
  exact (measurable_const.div ((measurable_const.mul measurable_id).sqrt)).ennreal_ofReal
lemma wa_meas (c lam : ℝ) : Measurable (wa d c lam) := by
  unfold wa
  exact ((by fun_prop : Continuous fun τ : ℝ => Real.exp (-lam * τ)).measurable.ennreal_ofReal).mul
    (wβ_meas c)
lemma wβ_pos {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ) : wβ d c τ ≠ 0 := by
  unfold wβ
  have := mom_nonneg (d := d) 1
  have : 0 < Real.sqrt (c * τ) := Real.sqrt_pos.2 (mul_pos hc hτ)
  exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
lemma E2_t (ha : GoodCoef c M a₀) (hc : 0 < c) {e : E} (he : ‖e‖ ≤ 1) {lam : ℝ}
    {h : ℝ × E → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h)
    {p : ℝ} (hp : 1 < p) (t : ℝ) :
    ∫⁻ x, ‖U a₀ lam (fun q => Dy h q e) t x‖ₑ ^ p ≤
      (∫⁻ τ in Set.Ioi 0, wa d c lam τ) ^ (p - 1) *
        ∫⁻ τ in Set.Ioi 0, wa d c lam τ * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p := by
  set G1 : ℝ × E → ℝ := fun q => Dy h q e
  have hG1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G1 ∧ HasCompactSupport G1 :=
    ⟨(Dy_scs h1 h2).1.clm_apply contDiff_const,
      (Dy_scs h1 h2).2.comp_left (g := fun L : E →L[ℝ] ℝ => L e) (by simp)⟩
  obtain ⟨L, S, hG⟩ := scs_lipbdd hG1.1 hG1.2
  set Jt : ℝ → E → ℝ := fun τ x => J a₀ G1 t (max τ 0) x
  have hJc : Continuous (fun q : ℝ × E => Jt q.1 q.2) :=
    (J_contOn ha hc.le hG).comp_continuous (f := fun q : ℝ × E => (t, max q.1 0, q.2))
      (by fun_prop) (fun q => show (0:ℝ) ≤ max q.1 0 from le_max_right _ _)
  set b : ℝ → E → ℝ≥0∞ := fun τ x => ‖Jt τ x‖ₑ * (wβ d c τ)⁻¹
  have hb : Measurable (fun q : ℝ × E => b q.1 q.2) :=
    hJc.measurable.enorm.mul ((wβ_meas c).comp measurable_fst).inv
  have step2 : ∀ x, ‖U a₀ lam G1 t x‖ₑ ≤ ∫⁻ τ in Set.Ioi 0, wa d c lam τ * b τ x := by
    intro x
    simp only [U]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq
      (setLIntegral_congr_fun measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_))
    rw [enorm_smul, Real.enorm_eq_ofReal (Real.exp_pos _).le]
    simp only [wa, b, Jt, max_eq_left hτ.le]
    rw [show ENNReal.ofReal (Real.exp (-lam * τ)) * wβ d c τ * (‖J a₀ G1 t τ x‖ₑ * (wβ d c τ)⁻¹)
        = ENNReal.ofReal (Real.exp (-lam * τ)) * ‖J a₀ G1 t τ x‖ₑ * (wβ d c τ * (wβ d c τ)⁻¹) by ring,
      ENNReal.mul_inv_cancel (wβ_pos hc hτ) ENNReal.ofReal_ne_top, mul_one]
  set R := ∫⁻ τ in Set.Ioi 0, wa d c lam τ
  calc ∫⁻ x, ‖U a₀ lam G1 t x‖ₑ ^ p
      ≤ ∫⁻ x, (∫⁻ τ in Set.Ioi 0, wa d c lam τ * b τ x) ^ p :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (step2 x) (by linarith)
    _ ≤ ∫⁻ x, R ^ (p - 1) * ∫⁻ τ in Set.Ioi 0, wa d c lam τ * b τ x ^ p :=
        lintegral_mono fun x => jensen_w _ hp (wa_meas c lam).aemeasurable
          (hb.comp (measurable_id.prodMk measurable_const)).aemeasurable
    _ = R ^ (p - 1) * ∫⁻ τ in Set.Ioi 0, ∫⁻ x, wa d c lam τ * b τ x ^ p := by
        have hm : Measurable fun q : E × ℝ => wa d c lam q.2 * b q.2 q.1 ^ p :=
          ((wa_meas c lam).comp measurable_snd).mul
            ((hb.comp (measurable_snd.prodMk measurable_fst)).pow_const p)
        rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ R ^ (p - 1) * ∫⁻ τ in Set.Ioi 0, wa d c lam τ * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p := by
        refine mul_le_mul_right ?_ _
        refine setLIntegral_mono' measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_
        have hbm : Measurable fun x => b τ x ^ p :=
          (hb.comp (measurable_const.prodMk measurable_id)).pow_const p
        rw [lintegral_const_mul _ hbm]
        refine mul_le_mul_right ?_ _
        have hJe : (fun x => J a₀ G1 t τ x) = fun x => Jt τ x := by
          funext x; simp only [Jt, max_eq_left hτ.le]
        have hJc' : Continuous fun x => J a₀ G1 t τ x := by
          rw [hJe]; exact hJc.comp (f := fun x : E => (τ, x)) (by fun_prop)
        have hJm : Measurable fun x => ‖J a₀ G1 t τ x‖ₑ ^ p := hJc'.measurable.enorm.pow_const p
        have hβ := wβ_pos (d := d) hc hτ
        have hβt : wβ d c τ ≠ ⊤ := ENNReal.ofReal_ne_top
        calc ∫⁻ x, b τ x ^ p = ∫⁻ x, ‖J a₀ G1 t τ x‖ₑ ^ p * ((wβ d c τ)⁻¹) ^ p :=
              lintegral_congr fun x => by
                simp only [b, Jt, max_eq_left hτ.le]
                rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
          _ = (∫⁻ x, ‖J a₀ G1 t τ x‖ₑ ^ p) * ((wβ d c τ)⁻¹) ^ p := lintegral_mul_const _ hJm
          _ ≤ (ENNReal.ofReal (mom d 1 / Real.sqrt (c * τ)) ^ p * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p) *
                ((wβ d c τ)⁻¹) ^ p := by
              gcongr
              exact J1_Lp ha hc he h1 h2 hp t hτ
          _ ≤ (wβ d c τ ^ p * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p) * ((wβ d c τ)⁻¹) ^ p := by
              gcongr
              unfold wβ
              refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by linarith)
                (Real.sqrt_nonneg _))
          _ = ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p := by
              rw [mul_comm (wβ d c τ ^ p), mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _
                (by linarith), ENNReal.mul_inv_cancel hβ hβt, ENNReal.one_rpow, mul_one]
lemma eLp_of_lint {X : Type*} [MeasurableSpace X] (μ : Measure X) {p : ℝ} (hp : 0 < p)
    {f g : X → ℝ} {R : ℝ≥0∞}
    (h : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤ R ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ R * eLpNorm g (ENNReal.ofReal p) μ := by
  have h0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
  calc (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (R ^ p * ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h (by positivity)
    _ = R * (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show p * (1 / p) = 1 by field_simp, ENNReal.rpow_one]
lemma E2_e (ha : GoodCoef c M a₀) (hc : 0 < c) {e : E} (he : ‖e‖ ≤ 1) {lam : ℝ} (hlam : 0 < lam)
    {h : ℝ × E → ℝ} (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ z : ℝ × E, ‖U a₀ lam (fun q => Dy h q e) z.1 z.2‖ₑ ^ p ≤
      (∫⁻ τ in Set.Ioi 0, wa d c lam τ) ^ p * ∫⁻ z, ‖h z‖ₑ ^ p := by
  set R := ∫⁻ τ in Set.Ioi 0, wa d c lam τ
  have hG1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q => Dy h q e) ∧
      HasCompactSupport (fun q => Dy h q e) :=
    ⟨(Dy_scs h1 h2).1.clm_apply contDiff_const,
      (Dy_scs h1 h2).2.comp_left (g := fun L : E →L[ℝ] ℝ => L e) (by simp)⟩
  obtain ⟨L, S, hG⟩ := scs_lipbdd hG1.1 hG1.2
  have hUc := U_cont ha hc.le hG hlam
  have hNp : Measurable fun s => ∫⁻ y, ‖h (s, y)‖ₑ ^ p :=
    (h1.continuous.measurable.enorm.pow_const p).lintegral_prod_right'
  have hmain : ∫⁻ s, ∫⁻ y, ‖h (s, y)‖ₑ ^ p = ∫⁻ z, ‖h z‖ₑ ^ p := by
    rw [Measure.volume_eq_prod, lintegral_prod _
      (h1.continuous.measurable.enorm.pow_const p).aemeasurable]
  rw [Measure.volume_eq_prod, lintegral_prod _ (hUc.measurable.enorm.pow_const p).aemeasurable]
  calc ∫⁻ t, ∫⁻ x, ‖U a₀ lam (fun q => Dy h q e) (t, x).1 (t, x).2‖ₑ ^ p
      ≤ ∫⁻ t, R ^ (p - 1) * ∫⁻ τ in Set.Ioi 0, wa d c lam τ * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p :=
        lintegral_mono fun t => E2_t ha hc he h1 h2 hp t
    _ = R ^ (p - 1) * ∫⁻ τ in Set.Ioi 0, ∫⁻ t, wa d c lam τ * ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p := by
        have hm : Measurable fun q : ℝ × ℝ => wa d c lam q.2 * ∫⁻ y, ‖h (q.1 + q.2, y)‖ₑ ^ p :=
          ((wa_meas c lam).comp measurable_snd).mul (hNp.comp (measurable_fst.add measurable_snd))
        rw [lintegral_const_mul _ hm.lintegral_prod_right', lintegral_lintegral_swap hm.aemeasurable]
    _ = R ^ (p - 1) * ∫⁻ τ in Set.Ioi 0, wa d c lam τ * ∫⁻ z, ‖h z‖ₑ ^ p := by
        congr 1
        refine lintegral_congr fun τ => ?_
        have hm2 : Measurable fun t : ℝ => ∫⁻ y, ‖h (t + τ, y)‖ₑ ^ p :=
          hNp.comp (measurable_id.add measurable_const)
        rw [lintegral_const_mul _ hm2, ← hmain]
        congr 1
        exact lintegral_add_right_eq_self (fun s => ∫⁻ y, ‖h (s, y)‖ₑ ^ p) τ
    _ = R ^ p * ∫⁻ z, ‖h z‖ₑ ^ p := by
        rw [lintegral_mul_const _ (wa_meas c lam), ← mul_assoc, rpow_sub_one_mul _ hp.le]
lemma R_eq (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) :
    ∫⁻ τ in Set.Ioi 0, wa d c lam τ =
      ENNReal.ofReal ((mom d 1 + 1) / Real.sqrt c * Real.sqrt Real.pi / Real.sqrt lam) := by
  have hm := mom_nonneg (d := d) 1
  have hK : 0 ≤ (mom d 1 + 1) / Real.sqrt c := by positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun τ => ENNReal.ofReal ((mom d 1 + 1) /
      Real.sqrt c) * ENNReal.ofReal (τ ^ (-(1 / 2 : ℝ)) * Real.exp (-(lam * τ))))
    (fun τ (hτ : 0 < τ) => ?_)]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_gamma hlam (by norm_num : (-1 : ℝ) < -(1 / 2)), ← ENNReal.ofReal_mul hK]
    congr 1
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      Real.div_rpow zero_le_one hlam.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
    ring
  · simp only [wa, wβ]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hK]
    congr 1
    rw [Real.sqrt_mul hc.le, Real.rpow_neg hτ.le, ← Real.sqrt_eq_rpow, neg_mul]
    have : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
    have : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
    field_simp
lemma U_apply1 (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam) {h : ℝ × E → ℝ}
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h) (t : ℝ) (x e : E) :
    U a₀ lam (Dy h) t x e = U a₀ lam (fun q => Dy h q e) t x := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  have i1 := U_integrable ha hc hH hlam t x
  simp only [U]
  rw [ContinuousLinearMap.integral_apply i1]
  congr 1; funext τ
  simp only [smul_apply, J, Pg]
  have i2 : Integrable (fun w => Dy h (t + τ, x + w)) (gm (Aint a₀ t (t + τ))) :=
    integrable_Pg (F := E →L[ℝ] ℝ) (hH.cont.comp (by fun_prop :
    Continuous fun y : E => (t + τ, y))) (fun y => hH.2.2 (t + τ, y)) (Aint a₀ t (t + τ)) x
  rw [ContinuousLinearMap.integral_apply i2]
lemma norm_lin_le (B : E →L[ℝ] ℝ) : ‖B‖ ≤ ∑ i, |B (EuclideanSpace.single i 1)| := by
  have hS : 0 ≤ ∑ i, |B (EuclideanSpace.single i (1 : ℝ))| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ hS fun x => ?_
  have e1 : B x = ∑ i, x i * B (EuclideanSpace.single i 1) := by
    conv_lhs => rw [decomp_E x]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [e1, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  have hx : |x i| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x i
  gcongr
lemma E2_bound (c M : ℝ) (hc : 0 < c) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ a₀ : ℝ → E →L[ℝ] E, GoodCoef c M a₀ →
    ∀ lam : ℝ, 0 < lam → ∀ h : ℝ × E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h →
      HasCompactSupport h →
      eLpNorm (fun z : ℝ × E => U a₀ lam (Dy h) z.1 z.2) (ENNReal.ofReal ((d : ℝ) + 2)) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 2)) volume := by
  have hm := mom_nonneg (d := d) 1
  set K1 := (mom d 1 + 1) / Real.sqrt c * Real.sqrt Real.pi
  refine ⟨(d : ℝ) * K1, by positivity, fun a₀ ha lam hlam h h1 h2 => ?_⟩
  set p : ℝ := (d : ℝ) + 2
  have hp : 1 < p := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set q := ENNReal.ofReal p
  have hq : 1 ≤ q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  set e : Fin d → E := fun i => EuclideanSpace.single i 1
  have he : ∀ i, ‖e i‖ ≤ 1 := fun i => by simp [e]
  obtain ⟨L, S, hH⟩ := scs_lipbdd (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  have hcont := U_cont ha hc.le hH hlam
  set F : Fin d → ℝ × E → ℝ := fun i z => U a₀ lam (Dy h) z.1 z.2 (e i)
  have hF : ∀ i, AEStronglyMeasurable (F i) volume := fun i =>
    (hcont.clm_apply continuous_const).aestronglyMeasurable
  have hFi : ∀ i, eLpNorm (F i) q volume ≤
      ENNReal.ofReal (K1 / Real.sqrt lam) * eLpNorm h q volume := fun i => by
    have := eLp_of_lint volume (by linarith) (E2_e ha hc (he i) hlam h1 h2 hp)
    rw [R_eq hc hlam] at this
    refine le_of_eq_of_le ?_ this
    congr 1; funext z
    exact U_apply1 ha hc.le hlam h1 h2 z.1 z.2 (e i)
  calc eLpNorm (fun z : ℝ × E => U a₀ lam (Dy h) z.1 z.2) q volume
      ≤ eLpNorm (∑ i, fun z => ‖F i z‖) q volume := by
        refine eLpNorm_mono fun z => ?_
        simp only [Finset.sum_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
        exact norm_lin_le _
    _ ≤ ∑ i, eLpNorm (fun z => ‖F i z‖) q volume :=
        eLpNorm_sum_le (fun i _ => (hF i).norm) hq
    _ ≤ ∑ i : Fin d, ENNReal.ofReal (K1 / Real.sqrt lam) * eLpNorm h q volume :=
        Finset.sum_le_sum fun i _ => by rw [eLpNorm_norm]; exact hFi i
    _ = ENNReal.ofReal ((d : ℝ) * K1 / Real.sqrt lam) * eLpNorm h q volume := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (d : ℝ) * K1 / Real.sqrt lam = (d : ℝ) * (K1 / Real.sqrt lam) by ring,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_assoc]
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
noncomputable def wE1 (d : ℕ) (c lam p τ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-lam * τ)) *
    ENNReal.ofReal ((2 * Real.pi * (c * τ)) ^ (-(d : ℝ) / 2)) ^ (1 / p)
lemma wE1_meas (c lam p : ℝ) : Measurable (wE1 d c lam p) := by
  unfold wE1
  refine ((by fun_prop : Continuous fun τ : ℝ => Real.exp (-lam * τ)).measurable.ennreal_ofReal).mul
    ((Measurable.ennreal_ofReal ?_).pow_const _)
  exact (measurable_const.mul (measurable_const.mul measurable_id)).pow_const _
lemma E1_pt (ha : GoodCoef c M a₀) (hc : 0 < c) {lam : ℝ} {h : ℝ × E → ℝ}
    (h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (h2 : HasCompactSupport h) {p : ℝ} (hp : 1 < p)
    (t : ℝ) (x : E) :
    ‖U a₀ lam h t x‖ₑ ≤ (∫⁻ τ in Set.Ioi 0, wE1 d c lam p τ ^ Real.conjExponent p) ^
      (1 / Real.conjExponent p) * (∫⁻ z, ‖h z‖ₑ ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  set q := Real.conjExponent p
  have hp0 : 0 < p := hpq.pos
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  set Np : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ‖h (s, y)‖ₑ ^ p
  have hNp : Measurable Np := (h1.continuous.measurable.enorm.pow_const p).lintegral_prod_right'
  have hmain : ∫⁻ s, Np s = ∫⁻ z, ‖h z‖ₑ ^ p := by
    rw [Measure.volume_eq_prod, lintegral_prod _
      (h1.continuous.measurable.enorm.pow_const p).aemeasurable]
  have s1 : ‖U a₀ lam h t x‖ₑ ≤
      ∫⁻ τ in Set.Ioi 0, wE1 d c lam p τ * Np (t + τ) ^ (1 / p) := by
    simp only [U]
    refine (enorm_integral_le_lintegral_enorm _).trans
      (setLIntegral_mono' measurableSet_Ioi fun τ (hτ : 0 < τ) => ?_)
    rw [enorm_smul, Real.enorm_eq_ofReal (Real.exp_pos _).le, wE1, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hv : 0 < c * τ := mul_pos hc hτ
    have hB := Aint_sub_psd ha hc.le (show t ≤ t + τ by linarith) (v := c * τ) (by simp)
    have := Pg_sup hB hv ((h1.continuous.comp (by fun_prop : Continuous fun y : E => (t + τ, y))))
      (fun y => hH.2.2 (t + τ, y)) hp x
    rw [sub_add_cancel] at this
    simp only [J]
    rw [mul_comm]
    exact this
  refine s1.trans ?_
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq.symm (wE1_meas c lam p).aemeasurable
    ((hNp.comp (measurable_const.add measurable_id)).pow_const _).aemeasurable).trans ?_
  refine mul_le_mul_right ?_ _
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  calc ∫⁻ τ in Set.Ioi 0, (Np (t + τ) ^ (1 / p)) ^ p
      = ∫⁻ τ in Set.Ioi 0, Np (t + τ) := by
        congr 1; funext τ
        rw [← ENNReal.rpow_mul, show 1 / p * p = 1 by field_simp, ENNReal.rpow_one]
    _ ≤ ∫⁻ τ, Np (t + τ) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, ‖h z‖ₑ ^ p := by rw [lintegral_add_left_eq_self Np t, hmain]
lemma W_ne_top (hc : 0 < c) {lam : ℝ} (hlam : 0 < lam) {p : ℝ} (hp : 1 < p)
    (hβ : (d : ℝ) / 2 * (1 / p * Real.conjExponent p) < 1) :
    ∫⁻ τ in Set.Ioi 0, wE1 d c lam p τ ^ Real.conjExponent p ≠ ⊤ := by
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  set q := Real.conjExponent p
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := hpq.pos
  set β := (d : ℝ) / 2 * (1 / p * q)
  have hβ0 : 0 ≤ β := by positivity
  set K := (2 * Real.pi * c) ^ (-β)
  have hK : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun τ => ENNReal.ofReal K *
      ENNReal.ofReal (τ ^ (-β) * Real.exp (-((lam * q) * τ)))) (fun τ (hτ : 0 < τ) => ?_)]
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lint_gamma (mul_pos hlam hq0) (by linarith : (-1 : ℝ) < -β)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · simp only [wE1]
    have hg : 0 ≤ (2 * Real.pi * (c * τ)) ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hq0.le,
      ENNReal.ofReal_rpow_of_nonneg hg (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK]
    congr 1
    rw [← Real.exp_mul, ← Real.rpow_mul (by positivity),
      show 2 * Real.pi * (c * τ) = (2 * Real.pi * c) * τ by ring,
      Real.mul_rpow (by positivity) hτ.le]
    have e1 : -(d : ℝ) / 2 * (1 / p * q) = -β := by simp only [β]; ring
    rw [e1]
    have e2 : -lam * τ * q = -(lam * q * τ) := by ring
    rw [e2]
    ring
lemma E1_bound (c M : ℝ) (hc : 0 < c) (lam : ℝ) (hlam : 0 < lam) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ a₀ : ℝ → E →L[ℝ] E, GoodCoef c M a₀ → ∀ h : ℝ × E → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h → ∀ z : ℝ × E,
        ENNReal.ofReal |U a₀ lam h z.1 z.2| ≤
          ENNReal.ofReal C₀ * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 2)) volume := by
  set p : ℝ := (d : ℝ) + 2
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp : 1 < p := by linarith
  have hpq : p.HolderConjugate (Real.conjExponent p) := .conjExponent hp
  set q := Real.conjExponent p
  have hβ : (d : ℝ) / 2 * (1 / p * q) < 1 := by
    rw [hpq.conjugate_eq]
    have : p - 1 = (d : ℝ) + 1 := by simp only [p]; ring
    rw [this]
    have hp' : p ≠ 0 := by positivity
    rw [show (d : ℝ) / 2 * (1 / p * (p / ((d : ℝ) + 1))) = (d : ℝ) / (2 * ((d : ℝ) + 1)) by
      field_simp]
    rw [div_lt_one (by positivity)]; linarith
  set W := ∫⁻ τ in Set.Ioi 0, wE1 d c lam p τ ^ q
  have hW := W_ne_top (d := d) hc hlam hp hβ
  refine ⟨(W ^ (1 / q)).toReal, ENNReal.toReal_nonneg, fun a₀ ha h h1 h2 z => ?_⟩
  rw [ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg (by
    have := hpq.symm.pos; positivity) hW), ← Real.enorm_eq_ofReal_abs,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
  exact E1_pt ha hc h1 h2 hp z.1 z.2
end EthierKurtz.AN
end
section
open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal
set_option synthInstance.maxHeartbeats 400000
namespace EthierKurtz.AN
theorem main (hP : PCZStmt) (d : ℕ) [NeZero d] (c M : ℝ) (hc : 0 < c) :
    ∃ p : ℝ, ((d : ℝ) + 2) / 2 < p ∧ ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∀ lam : ℝ, 1 ≤ lam → ∃ C₀ : ℝ, 0 ≤ C₀ ∧
    ∀ a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      Measurable a₀ →
      (∀ t u v, inner ℝ (a₀ t u) v = inner ℝ u (a₀ t v)) →
      (∀ t (θ : EuclideanSpace ℝ (Fin d)), c * ‖θ‖ ^ 2 ≤ inner ℝ θ (a₀ t θ)) →
      (∀ t, ‖a₀ t‖ ≤ M) →
      ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
      ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
        Continuous u ∧
        (∀ t, ContDiff ℝ ∞ (fun x => u (t, x))) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fun x => u (z.1, x)) z.2) ∧
        Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
          fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2) ∧
        (∃ B : ℝ, ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
          ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖ ≤ B ∧
          ‖fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2‖ ≤ B) ∧
        (∀ z, ENNReal.ofReal |u z| ≤
          ENNReal.ofReal C₀ * eLpNorm h (ENNReal.ofReal p) volume) ∧
        (∀ (x : EuclideanSpace ℝ (Fin d)) (s t : ℝ), s ≤ t →
          u (t, x) - u (s, x) = ∫ r in s..t,
            (lam * u (r, x) - diffusionOperator (fun _ => a₀ r) (fun _ => 0)
              (fun y => u (r, y)) x - h (r, x))) ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => fderiv ℝ (fun x => u (z.1, x)) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal p) volume ∧
        eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
            fderiv ℝ (fderiv ℝ (fun x => u (z.1, x))) z.2)
          (ENNReal.ofReal p) volume ≤
            ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal p) volume := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  refine ⟨(d : ℝ) + 2, by linarith, ?_⟩
  obtain ⟨C₁, hC₁, hE2⟩ := E2_bound (d := d) c M hc
  obtain ⟨C₂, hC₂, hD2⟩ := D2_bound (d := d) hP c M hc
  refine ⟨C₁, C₂, hC₁, hC₂, fun lam hlam1 => ?_⟩
  have hlam : 0 < lam := by linarith
  obtain ⟨C₀, hC₀, hE1⟩ := E1_bound (d := d) c M hc lam hlam
  refine ⟨C₀, hC₀, fun a₀ hmeas hsym hell hbd h h1 h2 => ?_⟩
  have ha : GoodCoef c M a₀ := ⟨hmeas, hsym, hell, hbd⟩
  have hc' : 0 ≤ c := hc.le
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  obtain ⟨L₁, S₁, hH₁⟩ := scs_lipbdd (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  obtain ⟨L₂, S₂, hH₂⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  have eD1 : (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun x => U a₀ lam h z.1 x) z.2) = fun z => U a₀ lam (Dy h) z.1 z.2 := by
    funext z; rw [fderiv_U ha hc' hlam h1 h2 z.1]
  have eD2 : (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fderiv ℝ (fun x => U a₀ lam h z.1 x)) z.2) =
        fun z => U a₀ lam (Dy (Dy h)) z.1 z.2 := by
    funext z; exact fderiv2_U ha hc' hlam h1 h2 z.2 z.1
  refine ⟨fun z => U a₀ lam h z.1 z.2, U_cont ha hc' hH hlam,
    fun t => U_contDiff_top ha hc' hlam h h1 h2 t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun x => U a₀ lam h z.1 x) z.2)
    rw [eD1]; exact U_cont ha hc' hH₁ hlam
  · show Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fderiv ℝ (fun x => U a₀ lam h z.1 x)) z.2)
    rw [eD2]; exact U_cont ha hc' hH₂ hlam
  · refine ⟨max (∫ τ in Set.Ioi (0:ℝ), Real.exp (-lam * τ) * S₁)
      (∫ τ in Set.Ioi (0:ℝ), Real.exp (-lam * τ) * S₂), fun z => ⟨?_, ?_⟩⟩
    · have := congrFun eD1 z
      simp only at this ⊢
      rw [this]
      exact (U_norm_le ha hc' hH₁ hlam z.1 z.2).trans (le_max_left _ _)
    · have := congrFun eD2 z
      simp only at this ⊢
      rw [this]
      exact (U_norm_le ha hc' hH₂ hlam z.1 z.2).trans (le_max_right _ _)
  · exact hE1 a₀ ha h h1 h2
  · intro x s t hst
    exact pde_identity ha hc' hlam h1 h2 x hst
  · show eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fun x => U a₀ lam h z.1 x) z.2) _ volume ≤ _
    rw [eD1]; exact hE2 a₀ ha lam hlam h h1 h2
  · show eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      fderiv ℝ (fderiv ℝ (fun x => U a₀ lam h z.1 x)) z.2) _ volume ≤ _
    rw [eD2]; exact hD2 a₀ ha lam hlam h h1 h2
end EthierKurtz.AN
end


