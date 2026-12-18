-- Prove2me | solution 1 for PairwiseQHT.eq_A1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:42:21.49248+00:00
-- url     : https://prove2.me/submissions/9eee70a3-6dac-4ce2-8db6-57bdf35e72c9

import Mathlib
import Definitions.hex_ac.hex_c0.Def_PairwiseQHT_Superop

open MeasureTheory
open scoped ComplexOrder

open PairwiseQHT

section aux

open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H]

lemma spec_lower (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (hYinv : IsUnit Y) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ spectrum ℝ Y, c ≤ x := by
  by_cases hne : (spectrum ℝ Y).Nonempty
  · have hcpt : IsCompact (spectrum ℝ Y) := spectrum.isCompact Y
    obtain ⟨x0, hx0, hmin⟩ := hcpt.exists_isMinOn hne continuousOn_id
    refine ⟨x0, ?_, fun x hx => hmin hx⟩
    have h0 : 0 ≤ x0 := spectrum_nonneg_of_nonneg hY hx0
    have hne0 : x0 ≠ 0 := by
      intro h
      rw [h] at hx0
      exact (spectrum.zero_notMem_iff ℝ).2 hYinv hx0
    exact lt_of_le_of_ne h0 (Ne.symm hne0)
  · refine ⟨1, one_pos, fun x hx => absurd ⟨x, hx⟩ hne⟩

lemma exp_norm_le (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (c : ℝ) (hc : ∀ x ∈ spectrum ℝ Y, c ≤ x)
    (t : ℝ) (ht : 0 ≤ t) : ‖NormedSpace.exp (t • (-Y))‖ ≤ Real.exp (-(c * t)) := by
  have hsa : IsSelfAdjoint Y := hY.isSelfAdjoint
  have hg : cfc (fun x : ℝ => -(t * x)) Y = t • (-Y) := by
    rw [cfc_neg (fun x : ℝ => t * x) Y, cfc_const_mul t (fun x : ℝ => x) Y, cfc_id' ℝ Y, smul_neg]
  have hsa2 : IsSelfAdjoint (t • (-Y)) := by
    rw [← hg]
    exact cfc_predicate _ Y
  rw [← CFC.real_exp_eq_normedSpace_exp hsa2]
  apply norm_cfc_le (Real.exp_pos _).le
  intro x hx
  rw [← hg, cfc_map_spectrum (fun x : ℝ => -(t * x)) Y] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.2
  have := hc y hy
  nlinarith

lemma E_cont (Y : H →L[ℂ] H) : Continuous (fun t : ℝ => NormedSpace.exp (t • (-Y))) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const (-Y) t).continuousAt

lemma g_bound (Y Z : H →L[ℂ] H) (hY : 0 ≤ Y) (c : ℝ) (hc : ∀ x ∈ spectrum ℝ Y, c ≤ x)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y))‖ ≤
      ‖Z‖ * Real.exp (-(2 * c) * t) := by
  have h1 := exp_norm_le Y hY c hc t ht
  calc ‖NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y))‖
      ≤ ‖NormedSpace.exp (t • (-Y))‖ * ‖Z‖ * ‖NormedSpace.exp (t • (-Y))‖ := by
        refine le_trans (norm_mul_le _ _) ?_
        exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ Real.exp (-(c * t)) * ‖Z‖ * Real.exp (-(c * t)) := by
        gcongr
    _ = ‖Z‖ * Real.exp (-(2 * c) * t) := by
        rw [mul_comm (Real.exp _) ‖Z‖, mul_assoc, ← Real.exp_add]
        congr 2
        ring

lemma g_integrable (Y Z : H →L[ℂ] H) (hY : 0 ≤ Y) (c : ℝ) (hcpos : 0 < c)
    (hc : ∀ x ∈ spectrum ℝ Y, c ≤ x) :
    IntegrableOn (fun t : ℝ => NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y)))
      (Set.Ioi 0) := by
  have hint : IntegrableOn (fun t : ℝ => ‖Z‖ * Real.exp (-(2 * c) * t)) (Set.Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 2 * c)).const_mul _
  refine hint.mono' ?_ ?_
  · exact (((E_cont Y).mul continuous_const).mul (E_cont Y)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact g_bound Y Z hY c hc t (le_of_lt ht)

lemma ftc_g (Y Z : H →L[ℂ] H) (hY : 0 ≤ Y) (c : ℝ) (hcpos : 0 < c)
    (hc : ∀ x ∈ spectrum ℝ Y, c ≤ x) :
    ∫ t in Set.Ioi (0 : ℝ), (Y * (NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y))) +
      (NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y))) * Y) = Z := by
  set E : ℝ → (H →L[ℂ] H) := fun t => NormedSpace.exp (t • (-Y)) with hE
  set f : ℝ → (H →L[ℂ] H) := fun t => E t * Z * E t with hf
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt f
      (-(Y * (E x * Z * E x) + (E x * Z * E x) * Y)) x := by
    intro x _
    have h1 : HasDerivAt E ((-Y) * E x) x := hasDerivAt_exp_smul_const' (-Y) x
    have h2 : HasDerivAt E (E x * (-Y)) x := hasDerivAt_exp_smul_const (-Y) x
    have h3 : HasDerivAt (fun y => E y * Z * E y)
        ((-Y) * E x * Z * E x + E x * Z * (E x * (-Y))) x := (h1.mul_const Z).fun_mul h2
    have e : (-Y) * E x * Z * E x + E x * Z * (E x * (-Y)) =
        -(Y * (E x * Z * E x) + (E x * Z * E x) * Y) := by noncomm_ring
    rw [e] at h3
    exact h3
  have hfint : IntegrableOn (fun x => -(Y * (E x * Z * E x) + (E x * Z * E x) * Y))
      (Set.Ioi 0) := by
    have hg := g_integrable Y Z hY c hcpos hc
    have hl : IntegrableOn (fun x => Y * (E x * Z * E x)) (Set.Ioi 0) :=
      hg.const_mul Y
    have hr : IntegrableOn (fun x => (E x * Z * E x) * Y) (Set.Ioi 0) :=
      hg.mul_const Y
    exact (hl.add hr).neg
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hb : Tendsto (fun t : ℝ => ‖Z‖ * Real.exp (-(2 * c) * t)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => Real.exp (-(2 * c) * t)) atTop (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.comp
          ((tendsto_id.const_mul_atTop_of_neg (by linarith : -(2 * c) < 0)))
        exact h
      simpa using this.const_mul ‖Z‖
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact g_bound Y Z hY c hc t ht
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hfint hlim
  have hf0 : f 0 = Z := by
    simp [hf, hE]
  rw [hf0, zero_sub, integral_neg] at hftc
  exact neg_injective hftc


lemma Esa (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (t : ℝ) : IsSelfAdjoint (NormedSpace.exp (t • (-Y))) := by
  have h1 : IsSelfAdjoint (-Y) := hY.isSelfAdjoint.neg
  have h2 : IsSelfAdjoint (t • (-Y)) := (IsSelfAdjoint.all t).smul h1
  exact h2.exp

lemma Kpos (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (Z : H →L[ℂ] H) (hZ : 0 ≤ Z) :
    0 ≤ (2 : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
      NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y)) := by
  have hnn : 0 ≤ ∫ t in Set.Ioi (0 : ℝ),
      NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y)) :=
    integral_nonneg (fun t => (Esa Y hY t).conjugate_nonneg hZ)
  have h2 : (2 : ℂ) • (∫ t in Set.Ioi (0 : ℝ),
      NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y))) =
      (2 : ℝ) • (∫ t in Set.Ioi (0 : ℝ),
        NormedSpace.exp (t • (-Y)) * Z * NormedSpace.exp (t • (-Y))) := by
    rw [← Complex.coe_smul]
    norm_num
  rw [h2]
  exact smul_nonneg (by norm_num) hnn

theorem eqA1_main (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (hYinv : IsUnit Y) :
    (∀ Z : H →L[ℂ] H,
      IntegrableOn (fun t : ℝ => NormedSpace.exp ((-(t : ℂ)) • Y) * Z *
        NormedSpace.exp ((-(t : ℂ)) • Y)) (Set.Ioi 0) ∧
      pinv (omega Y) Z = (2 : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
        NormedSpace.exp ((-(t : ℂ)) • Y) * Z * NormedSpace.exp ((-(t : ℂ)) • Y)) ∧
    (∀ Z : H →L[ℂ] H, 0 ≤ Z → 0 ≤ pinv (omega Y) Z) := by
  obtain ⟨c, hcpos, hc⟩ := spec_lower Y hY hYinv
  have hsm : ∀ t : ℝ, (-(t : ℂ)) • Y = t • (-Y) := by
    intro t
    rw [smul_neg, ← Complex.coe_smul, neg_smul]
  simp only [hsm]
  set E : ℝ → (H →L[ℂ] H) := fun t => NormedSpace.exp (t • (-Y)) with hE
  have hint : ∀ Z, IntegrableOn (fun t => E t * Z * E t) (Set.Ioi 0) :=
    fun Z => g_integrable Y Z hY c hcpos hc
  -- the candidate inverse
  let K : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun Z => (2 : ℂ) • ∫ t in Set.Ioi (0 : ℝ), E t * Z * E t
      map_add' := by
        intro Z1 Z2
        rw [← smul_add, ← integral_add (hint Z1) (hint Z2)]
        congr 1
        apply integral_congr_ae
        filter_upwards with t
        simp only [mul_add, add_mul]
      map_smul' := by
        intro r Z
        simp only [RingHom.id_apply]
        have : ∫ t in Set.Ioi (0 : ℝ), E t * (r • Z) * E t =
            r • ∫ t in Set.Ioi (0 : ℝ), E t * Z * E t := by
          rw [← integral_smul]
          congr 1
          funext t
          rw [mul_smul_comm, smul_mul_assoc]
        rw [this, smul_comm] }
  have hK : ∀ Z, K Z = (2 : ℂ) • ∫ t in Set.Ioi (0 : ℝ), E t * Z * E t := fun Z => rfl
  have hright : ∀ Z, omega Y (K Z) = Z := by
    intro Z
    have hftc := ftc_g Y Z hY c hcpos hc
    have hl := (ContinuousLinearMap.mul ℂ (H →L[ℂ] H) Y).integral_comp_comm (hint Z)
    have hr := ((ContinuousLinearMap.mul ℂ (H →L[ℂ] H)).flip Y).integral_comp_comm (hint Z)
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
    rw [integral_add ((hint Z).const_mul Y) ((hint Z).mul_const Y), hl, hr] at hftc
    simp only [omega, leftMul, rightMul, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hK]
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_smul]
    norm_num
    exact hftc
  have hsurj : Function.Surjective (omega Y) := fun Z => ⟨K Z, hright Z⟩
  have hinj : Function.Injective (omega Y) := LinearMap.injective_iff_surjective.2 hsurj
  have hleft : ∀ Z, K (omega Y Z) = Z := by
    intro Z
    apply hinj
    rw [hright]
  have hMP : IsMoorePenrose (omega Y) K := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext Z
      simp only [LinearMap.comp_apply, hright]
    · ext Z
      simp only [LinearMap.comp_apply, hleft]
    · intro Z W
      simp only [hright]
    · intro Z W
      simp only [hleft]
  have hpinv : pinv (omega Y) = K := by
    have hex : ∃ T', IsMoorePenrose (omega Y) T' := ⟨K, hMP⟩
    unfold pinv
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    refine LinearMap.ext fun Z => ?_
    have h1 := congrArg (fun T => T (K Z)) hspec.1
    simp only [LinearMap.comp_apply, hright] at h1
    exact hinj (h1.trans (hright Z).symm)
  refine ⟨fun Z => ⟨hint Z, by rw [hpinv, hK]⟩, ?_⟩
  intro Z hZ
  rw [hpinv, hK]
  exact Kpos Y hY Z hZ

end aux

/-- Lee–Lami, arXiv:2609.28440v1, Eq. (A1) (Appendix A), p. 7: for `Y > 0` on a
finite-dimensional complex Hilbert space, `Ω_Y^{-1}(Z) = 2∫_0^∞ e^{−tY} Z e^{−tY} dt` for every
operator `Z` (the integrand is integrable), and `Ω_Y^{-1}` is positive preserving. -/
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] (Y : H →L[ℂ] H) (hY : 0 ≤ Y) (hYinv : IsUnit Y) :
    (∀ Z : H →L[ℂ] H,
      IntegrableOn (fun t : ℝ => NormedSpace.exp ((-(t : ℂ)) • Y) * Z *
        NormedSpace.exp ((-(t : ℂ)) • Y)) (Set.Ioi 0) ∧
      pinv (omega Y) Z = (2 : ℂ) • ∫ t in Set.Ioi (0 : ℝ),
        NormedSpace.exp ((-(t : ℂ)) • Y) * Z * NormedSpace.exp ((-(t : ℂ)) • Y)) ∧
    (∀ Z : H →L[ℂ] H, 0 ≤ Z → 0 ≤ pinv (omega Y) Z)  := eqA1_main Y hY hYinv
