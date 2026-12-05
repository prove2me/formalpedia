-- Prove2me | solution 1 for VRAccelCLT.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-05T15:38:50.006288+00:00
-- url     : https://prove2.me/submissions/a6da3773-7d26-45e6-8bbb-02dab9c2d0c5

import Mathlib
import Definitions.hex_20.hex_3b.Def_VRAccelCLT_SmoothStronglyConvex
import Definitions.hex_a1.hex_50.Def_VRAccelCLT_IsVRNoise
import Definitions.hex_72.hex_8a.Def_VRAccelCLT_IsAlg2Run

open MeasureTheory VRAccelCLT

section CalculusHelpers

private lemma hasDerivAt_comp_seg {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hcd : ContDiff ℝ 1 f) (x y : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • (y - x)))
      (inner ℝ (gradient f (x + t • (y - x))) (y - x)) t := by
  have hdiff : Differentiable ℝ f := hcd.differentiable (by norm_num)
  have hf : HasFDerivAt f (fderiv ℝ f (x + t • (y - x))) (x + t • (y - x)) :=
    (hdiff (x + t • (y - x))).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
    have h1 : HasDerivAt (fun s : ℝ => s • (y - x)) ((1 : ℝ) • (y - x)) t :=
      (hasDerivAt_id t).smul_const (y - x)
    simpa [one_smul] using h1.const_add x
  have hcomp : HasDerivAt (fun s : ℝ => f (x + s • (y - x)))
      ((fderiv ℝ f (x + t • (y - x))) (y - x)) t :=
    hf.comp_hasDerivAt t hline
  have hgrad : (fderiv ℝ f (x + t • (y - x))) (y - x) =
      inner ℝ (gradient f (x + t • (y - x))) (y - x) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rwa [hgrad] at hcomp

private lemma gradient_continuous_of_lip {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L : ℝ}
    (hL : 0 < L)
    (hlip : ∀ x x' : EuclideanSpace ℝ (Fin m), ‖gradient f x - gradient f x'‖ ≤ L * ‖x - x'‖) :
    Continuous (gradient f) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨L, le_of_lt hL⟩) fun x x' => ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact hlip x x'

private lemma gradient_eq_zero_of_isMin {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {xstar : EuclideanSpace ℝ (Fin m)} (hmin : ∀ z, f xstar ≤ f z) :
    gradient f xstar = 0 := by
  have hloc : IsLocalMin f xstar := Filter.Eventually.of_forall hmin
  have hf0 : fderiv ℝ f xstar = 0 := hloc.fderiv_eq_zero
  simp [gradient, hf0]

private lemma f_sub_eq_integral_grad {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    (hA1 : SmoothStronglyConvex f L η) (x y : EuclideanSpace ℝ (Fin m)) :
    f y - f x - inner ℝ (gradient f x) (y - x) =
      ∫ t in (0 : ℝ)..1,
        inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) := by
  rcases hA1 with ⟨hcd, hL, hlip, _, _⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_of_lip hL hlip
  have hcont1 : Continuous (fun t : ℝ => inner ℝ (gradient f (x + t • (y - x))) (y - x)) := by
    have h1 : Continuous (fun t : ℝ => x + t • (y - x)) := by fun_prop
    exact (hcont_g.comp h1).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, inner ℝ (gradient f (x + t • (y - x))) (y - x) = f y - f x := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => f (x + s • (y - x)))
      (f' := fun t : ℝ => inner ℝ (gradient f (x + t • (y - x))) (y - x))
      (fun t _ => hasDerivAt_comp_seg hcd x y t)
      (hcont1.intervalIntegrable 0 1)
    simpa [one_smul, zero_smul] using h
  have hconst : ∫ _t in (0 : ℝ)..1, inner ℝ (gradient f x) (y - x) =
      inner ℝ (gradient f x) (y - x) := by
    simp
  rw [← hftc, ← hconst, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1)]
  congr 1
  ext t
  rw [inner_sub_left]

private lemma descent_lemma {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    (hA1 : SmoothStronglyConvex f L η) (x y : EuclideanSpace ℝ (Fin m)) :
    f y ≤ f x + inner ℝ (gradient f x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  have heq := f_sub_eq_integral_grad hA1 x y
  rcases hA1 with ⟨_, hL, hlip, _, _⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_of_lip hL hlip
  have hcont_lhs : Continuous
      (fun t : ℝ => inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x)) := by
    have h1 : Continuous (fun t : ℝ => x + t • (y - x)) := by fun_prop
    exact ((hcont_g.comp h1).sub continuous_const).inner continuous_const
  have hcont_rhs : Continuous (fun t : ℝ => L * ‖y - x‖ ^ 2 * t) := by fun_prop
  have hmono : ∫ t in (0 : ℝ)..1,
        inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) ≤
      ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont_lhs.intervalIntegrable 0 1)
      (hcont_rhs.intervalIntegrable 0 1) fun t ht => ?_
    calc inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x)
        ≤ ‖gradient f (x + t • (y - x)) - gradient f x‖ * ‖y - x‖ :=
          real_inner_le_norm _ _
      _ ≤ (L * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
      _ = L * ‖y - x‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          ring
  have hrhs : ∫ t in (0 : ℝ)..1, L * ‖y - x‖ ^ 2 * t = L / 2 * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by rw [integral_id]; norm_num
    rw [h1]; ring
  linarith

private lemma strongly_convex_quad_lower {m : ℕ} {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    (hA1 : SmoothStronglyConvex f L η) (x y : EuclideanSpace ℝ (Fin m)) :
    f x + inner ℝ (gradient f x) (y - x) + η / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have heq := f_sub_eq_integral_grad hA1 x y
  rcases hA1 with ⟨_, hL, hlip, _, hsc⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_of_lip hL hlip
  have hcont_rhs : Continuous
      (fun t : ℝ => inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x)) := by
    have h1 : Continuous (fun t : ℝ => x + t • (y - x)) := by fun_prop
    exact ((hcont_g.comp h1).sub continuous_const).inner continuous_const
  have hcont_lhs : Continuous (fun t : ℝ => η * ‖y - x‖ ^ 2 * t) := by fun_prop
  have hmono : ∫ t in (0 : ℝ)..1, η * ‖y - x‖ ^ 2 * t ≤
      ∫ t in (0 : ℝ)..1,
        inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont_lhs.intervalIntegrable 0 1)
      (hcont_rhs.intervalIntegrable 0 1) fun t ht => ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have h := hsc (x + t • (y - x)) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        inner_smul_right] at h
      have h' : t * (η * ‖y - x‖ ^ 2 * t) ≤
          t * inner ℝ (gradient f (x + t • (y - x)) - gradient f x) (y - x) := by
        linarith [show η * (t * ‖y - x‖) ^ 2 = t * (η * ‖y - x‖ ^ 2 * t) by ring]
      exact le_of_mul_le_mul_left h' ht_pos
  have hlhs : ∫ t in (0 : ℝ)..1, η * ‖y - x‖ ^ 2 * t = η / 2 * ‖y - x‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    have h1 : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by rw [integral_id]; norm_num
    rw [h1]; ring
  linarith

private lemma eta_le_L_of_pos {m : ℕ} (hm : 0 < m) {f : EuclideanSpace ℝ (Fin m) → ℝ} {L η : ℝ}
    (hA1 : SmoothStronglyConvex f L η) : η ≤ L := by
  rcases hA1 with ⟨_, _, hlip, _, hsc⟩
  let e : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have h1 := hsc e 0
  have h2 := hlip e 0
  simp only [sub_zero, he, one_pow, mul_one] at h1 h2
  have h3 : inner ℝ (gradient f e - gradient f 0) e ≤ ‖gradient f e - gradient f 0‖ * ‖e‖ :=
    real_inner_le_norm _ _
  rw [he, mul_one] at h3
  linarith

end CalculusHelpers

section ProbabilityHelpers

private lemma memLp_two_inner_integrable {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {u v : Ω → EuclideanSpace ℝ (Fin m)}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω => inner ℝ (u ω) (v ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => inner ℝ (u ω) (v ω)) μ :=
    hu.aestronglyMeasurable.inner hv.aestronglyMeasurable
  have hdom : Integrable (fun ω => (‖u ω‖ ^ 2 + ‖v ω‖ ^ 2) / 2) μ :=
    ((hu.norm.integrable_sq).add (hv.norm.integrable_sq)).div_const 2
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  have h1 : |inner ℝ (u ω) (v ω)| ≤ ‖u ω‖ * ‖v ω‖ := abs_real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma memLp_two_coord {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {u : Ω → EuclideanSpace ℝ (Fin m)} (hu : MemLp u 2 μ) (i : Fin m) :
    MemLp (fun ω => u ω i) 2 μ := by
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  refine MemLp.mono' hu.norm (P.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  exact PiLp.norm_apply_le (u ω) i

private lemma condExp_coord_eq_zero {m : ℕ} {Ω : Type*} {m' m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm' : m' ≤ m0)
    {ξ : Ω → EuclideanSpace ℝ (Fin m)} (hξ_int : Integrable ξ μ)
    (hξ_ce : μ[ξ | m'] =ᵐ[μ] 0) (i : Fin m) :
    μ[fun ω => ξ ω i | m'] =ᵐ[μ] 0 := by
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP_int : Integrable (fun ω => ξ ω i) μ := P.integrable_comp hξ_int
  have hzero : Integrable (fun _ : Ω => (0 : ℝ)) μ := integrable_zero _ _ _
  have hmeas : StronglyMeasurable[m'] (fun _ : Ω => (0 : ℝ)) := stronglyMeasurable_const
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm' hP_int
    (fun s _ _ => hzero.integrableOn) (fun s hs _ => ?_) hmeas.aestronglyMeasurable
  have h1 : ∫ ω in s, ξ ω i ∂μ = P (∫ ω in s, ξ ω ∂μ) :=
    P.integral_comp_comm hξ_int.integrableOn
  have h2 : ∫ ω in s, ξ ω ∂μ = ∫ ω in s, μ[ξ | m'] ω ∂μ :=
    (setIntegral_condExp hm' hξ_int hs).symm
  have h3 : ∫ ω in s, μ[ξ | m'] ω ∂μ = ∫ ω in s, (0 : EuclideanSpace ℝ (Fin m)) ∂μ :=
    setIntegral_congr_ae (hm' s hs) (hξ_ce.mono fun ω hω _ => hω)
  rw [h1, h2, h3, integral_zero, map_zero]
  simp

private lemma integral_inner_eq_zero_of_condExp_zero {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω} (hm' : m' ≤ m0)
    {u ξ : Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : StronglyMeasurable[m'] u) (hu_lp : MemLp u 2 μ)
    (hξ_lp : MemLp ξ 2 μ) (hξ_ce : μ[ξ | m'] =ᵐ[μ] 0) :
    ∫ ω, inner ℝ (u ω) (ξ ω) ∂μ = 0 := by
  have hcoord_int : ∀ i : Fin m, Integrable (fun ω => (u ω i) * (ξ ω i)) μ := by
    intro i
    have hui : MemLp (fun ω => u ω i) 2 μ := memLp_two_coord hu_lp i
    have hξi : MemLp (fun ω => ξ ω i) 2 μ := memLp_two_coord hξ_lp i
    have hdom : Integrable (fun ω => (‖u ω i‖ ^ 2 + ‖ξ ω i‖ ^ 2) / 2) μ :=
      ((hui.norm.integrable_sq).add (hξi.norm.integrable_sq)).div_const 2
    refine hdom.mono' (hui.aestronglyMeasurable.mul hξi.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    nlinarith [sq_nonneg (‖u ω i‖ - ‖ξ ω i‖)]
  have hinner_eq : (fun ω => inner ℝ (u ω) (ξ ω)) =
      fun ω => ∑ i : Fin m, (u ω i) * (ξ ω i) := by
    ext ω
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hinner_eq, integral_finsetSum _ fun i _ => hcoord_int i]
  refine Finset.sum_eq_zero fun i _ => ?_
  let P : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hui_meas : StronglyMeasurable[m'] (fun ω => u ω i) :=
    P.continuous.comp_stronglyMeasurable hu_meas
  have hξi_int : Integrable (fun ω => ξ ω i) μ :=
    P.integrable_comp (hξ_lp.integrable one_le_two)
  have hξi_ce : μ[fun ω => ξ ω i | m'] =ᵐ[μ] 0 :=
    condExp_coord_eq_zero hm' (hξ_lp.integrable one_le_two) hξ_ce i
  rw [← integral_condExp hm']
  have hmul : μ[fun ω => (u ω i) * (ξ ω i) | m'] =ᵐ[μ]
      fun ω => (u ω i) * μ[fun ω => ξ ω i | m'] ω :=
    condExp_mul_of_stronglyMeasurable_left hui_meas (hcoord_int i) hξi_int
  have hzero : μ[fun ω => (u ω i) * (ξ ω i) | m'] =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [hmul, hξi_ce] with ω h1 h2
    simp [h1, h2]
  rw [integral_congr_ae hzero, integral_zero]

private lemma integral_norm_sq_le_of_condExp_le {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω} (hm' : m' ≤ m0)
    {ξ : Ω → EuclideanSpace ℝ (Fin m)} {C : ℝ}
    (_hξ_lp : MemLp ξ 2 μ) (hce : μ[fun ω => ‖ξ ω‖ ^ 2 | m'] ≤ᵐ[μ] fun _ => C) :
    ∫ ω, ‖ξ ω‖ ^ 2 ∂μ ≤ C := by
  rw [← integral_condExp hm']
  calc ∫ ω, μ[fun ω => ‖ξ ω‖ ^ 2 | m'] ω ∂μ
      ≤ ∫ _ω, C ∂μ :=
        integral_mono_ae integrable_condExp (integrable_const C) hce
    _ = C := by simp

end ProbabilityHelpers

section EstimateSequence

private noncomputable def vSeq {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (η γ : ℝ) (x0 : EuclideanSpace ℝ (Fin m)) (w x : ℕ → Ω → EuclideanSpace ℝ (Fin m)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin m)
  | 0, _ => x0
  | k + 1, ω =>
      (1 - γ) • vSeq f η γ x0 w x k ω + γ • x k ω - (γ / η) • (gradient f (x k ω) + w k ω)

private noncomputable def φstarSeq {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (η γ : ℝ) (x0 : EuclideanSpace ℝ (Fin m)) (w x : ℕ → Ω → EuclideanSpace ℝ (Fin m)) :
    ℕ → Ω → ℝ
  | 0, _ => f x0
  | k + 1, ω =>
      (1 - γ) * φstarSeq f η γ x0 w x k ω + γ * f (x k ω) +
        η * γ * (1 - γ) / 2 * ‖x k ω - vSeq f η γ x0 w x k ω‖ ^ 2 -
        γ ^ 2 / (2 * η) * ‖gradient f (x k ω) + w k ω‖ ^ 2 +
        γ * (1 - γ) * inner ℝ (vSeq f η γ x0 w x k ω - x k ω) (gradient f (x k ω) + w k ω)

private noncomputable def pSeq {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (η α γ : ℝ) (w x : ℕ → Ω → EuclideanSpace ℝ (Fin m)) : ℕ → Ω → ℝ
  | 0, _ => 0
  | k + 1, ω =>
      (1 - γ) * pSeq f η α γ w x k ω + (α + (1 - γ) * γ / (2 * η)) * ‖w k ω‖ ^ 2 +
        α * inner ℝ (w k ω) (gradient f (x k ω))

private noncomputable def φxstarSeq {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (η γ : ℝ) (x0 xstar : EuclideanSpace ℝ (Fin m)) (w x : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (ω : Ω) : ℝ :=
  φstarSeq f η γ x0 w x k ω + η / 2 * ‖xstar - vSeq f η γ x0 w x k ω‖ ^ 2

private lemma vSeq_rel {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (η α γ β : ℝ) (x0 : EuclideanSpace ℝ (Fin m)) (w x y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hη : 0 < η) (hγ_pos : 0 < γ) (hγ_sq : γ ^ 2 = α * η) (hβ : β = (1 - γ) / (1 + γ))
    (hrun : IsAlg2Run f α β x0 w x y) :
    ∀ (k : ℕ) (ω : Ω), vSeq f η γ x0 w x k ω - x k ω = (1 / γ) • (x k ω - y k ω) := by
  rcases hrun with ⟨hx0, hy0, hstep⟩
  have h1pγ : 0 < 1 + γ := by linarith
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
  have hη_ne : η ≠ 0 := ne_of_gt hη
  have h1pγ_ne : 1 + γ ≠ 0 := ne_of_gt h1pγ
  have hγα : γ / η = (1 / γ) * α := by
    field_simp [hγ_ne, hη_ne]; linarith
  have h1mγ_β : (1 - γ) / γ = ((1 + γ) / γ) * β := by
    rw [hβ]; field_simp [hγ_ne, h1pγ_ne]
  have h1pβ : 1 + β = 2 / (1 + γ) := by
    rw [hβ]; field_simp [h1pγ_ne]; ring
  intro k
  induction k with
  | zero =>
    intro ω
    simp [vSeq, hx0 ω, hy0 ω]
  | succ k ih =>
    intro ω
    have h1 := (hstep k ω).1
    have h2 := (hstep k ω).2
    have hvk : vSeq f η γ x0 w x k ω = x k ω + (1 / γ) • (x k ω - y k ω) := by
      calc vSeq f η γ x0 w x k ω = x k ω + (vSeq f η γ x0 w x k ω - x k ω) := by abel
        _ = x k ω + (1 / γ) • (x k ω - y k ω) := by rw [ih ω]
    have hβ_yk : β • y k ω = (1 + β) • y (k + 1) ω - x (k + 1) ω := by
      rw [h2, smul_sub, add_smul, one_smul]; abel
    have hv_next : vSeq f η γ x0 w x (k + 1) ω =
        (1 / γ) • y (k + 1) ω - ((1 - γ) / γ) • y k ω := by
      simp only [vSeq]
      rw [hvk, h1, hγα]
      have hc1 : (1 - γ) + (1 - γ) / γ + γ = 1 / γ := by field_simp [hγ_ne]; ring
      have hcomb1 : (1 - γ) • (x k ω + (1 / γ) • (x k ω - y k ω)) + γ • x k ω =
          (1 / γ) • x k ω - ((1 - γ) / γ) • y k ω := by
        rw [smul_add, smul_smul, smul_sub]
        have hc2 : (1 - γ) * (1 / γ) = (1 - γ) / γ := by ring
        rw [hc2]
        calc (1 - γ) • x k ω + (((1 - γ) / γ) • x k ω - ((1 - γ) / γ) • y k ω) + γ • x k ω
            = ((1 - γ) + (1 - γ) / γ + γ) • x k ω - ((1 - γ) / γ) • y k ω := by
              rw [add_smul, add_smul]; abel
          _ = (1 / γ) • x k ω - ((1 - γ) / γ) • y k ω := by rw [hc1]
      rw [hcomb1, smul_sub, ← smul_smul]
      abel
    rw [hv_next, h1mγ_β, mul_smul, hβ_yk, smul_sub, ← mul_smul]
    have hc_y : (1 / γ) - ((1 + γ) / γ) * (1 + β) = -(1 / γ) := by
      rw [h1pβ]; field_simp [hγ_ne, h1pγ_ne]; ring
    have hc_x : ((1 + γ) / γ) - 1 = 1 / γ := by field_simp [hγ_ne]; ring
    calc (1 / γ) • y (k + 1) ω - (((1 + γ) / γ * (1 + β)) • y (k + 1) ω -
            ((1 + γ) / γ) • x (k + 1) ω) - x (k + 1) ω
        = ((1 / γ) - (1 + γ) / γ * (1 + β)) • y (k + 1) ω +
            ((1 + γ) / γ - 1) • x (k + 1) ω := by
          rw [sub_smul, sub_smul, one_smul]; abel
      _ = (-(1 / γ)) • y (k + 1) ω + (1 / γ) • x (k + 1) ω := by rw [hc_y, hc_x]
      _ = (1 / γ) • (x (k + 1) ω - y (k + 1) ω) := by rw [smul_sub, neg_smul]; abel

private lemma fy_le_φstarSeq_add_pSeq {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (L η α γ β : ℝ) (x0 : EuclideanSpace ℝ (Fin m)) (w x y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hA1 : SmoothStronglyConvex f L η) (hα : 0 < α) (hαL : α * L ≤ 1)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1) (hγ_sq : γ ^ 2 = α * η) (hβ : β = (1 - γ) / (1 + γ))
    (hrun : IsAlg2Run f α β x0 w x y) :
    ∀ (k : ℕ) (ω : Ω), f (y k ω) ≤ φstarSeq f η γ x0 w x k ω + pSeq f η α γ w x k ω := by
  have hη : 0 < η := hA1.2.2.2.1
  have h1mγ : 0 ≤ 1 - γ := by linarith
  have hv_rel := vSeq_rel f η α γ β x0 w x y hη hγ_pos hγ_sq hβ hrun
  intro k
  induction k with
  | zero =>
    intro ω
    simp [φstarSeq, pSeq, hrun.2.1 ω]
  | succ k ih =>
    intro ω
    let hk : EuclideanSpace ℝ (Fin m) := gradient f (x k ω) + w k ω
    have h1 : y (k + 1) ω = x k ω - α • hk := (hrun.2.2 k ω).1
    -- Lower bound on φstarSeq (k + 1) ω
    have hφ_lb : (1 - γ) * φstarSeq f η γ x0 w x k ω + γ * f (x k ω) -
        γ ^ 2 / (2 * η) * ‖hk‖ ^ 2 +
        (1 - γ) * inner ℝ (x k ω - y k ω) (gradient f (x k ω)) -
        (1 - γ) * γ / (2 * η) * ‖w k ω‖ ^ 2 ≤ φstarSeq f η γ x0 w x (k + 1) ω := by
      simp only [φstarSeq]
      have hvx := hv_rel k ω
      have hxv : x k ω - vSeq f η γ x0 w x k ω = (-(1 / γ)) • (x k ω - y k ω) := by
        rw [← neg_sub (vSeq f η γ x0 w x k ω) (x k ω), hvx, neg_smul]
      have hnorm_xv : ‖x k ω - vSeq f η γ x0 w x k ω‖ ^ 2 =
          (1 / γ ^ 2) * ‖x k ω - y k ω‖ ^ 2 := by
        rw [hxv, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hγ_pos)]
        ring
      have hγ_ne : γ ≠ 0 := ne_of_gt hγ_pos
      have hinner_vh : γ * (1 - γ) * inner ℝ (vSeq f η γ x0 w x k ω - x k ω) hk =
          (1 - γ) * inner ℝ (x k ω - y k ω) (gradient f (x k ω)) +
          (1 - γ) * inner ℝ (x k ω - y k ω) (w k ω) := by
        rw [hvx, inner_smul_left]
        simp only [conj_trivial, hk, inner_add_right]
        field_simp [hγ_ne]
      have hcoeff_xv : η * γ * (1 - γ) / 2 * ‖x k ω - vSeq f η γ x0 w x k ω‖ ^ 2 =
          η * (1 - γ) / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 := by
        rw [hnorm_xv]; field_simp [hγ_ne]
      change _ ≤ (1 - γ) * φstarSeq f η γ x0 w x k ω + γ * f (x k ω) +
          η * γ * (1 - γ) / 2 * ‖x k ω - vSeq f η γ x0 w x k ω‖ ^ 2 -
          γ ^ 2 / (2 * η) * ‖hk‖ ^ 2 +
          γ * (1 - γ) * inner ℝ (vSeq f η γ x0 w x k ω - x k ω) hk
      rw [hcoeff_xv, hinner_vh]
      -- Elementary completing-the-square inequality
      have hcs : -(‖x k ω - y k ω‖ * ‖w k ω‖) ≤ inner ℝ (x k ω - y k ω) (w k ω) := by
        have h1' := neg_abs_le (inner ℝ (x k ω - y k ω) (w k ω))
        have h2' := abs_real_inner_le_norm (x k ω - y k ω) (w k ω)
        linarith
      have hcs' : -(1 - γ) * (‖x k ω - y k ω‖ * ‖w k ω‖) ≤
          (1 - γ) * inner ℝ (x k ω - y k ω) (w k ω) := by
        have := mul_le_mul_of_nonneg_left hcs h1mγ; linarith
      have hquad : 0 ≤ η / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 -
          ‖x k ω - y k ω‖ * ‖w k ω‖ + γ / (2 * η) * ‖w k ω‖ ^ 2 := by
        have hpos : 0 < 2 * γ * η := by positivity
        have hid : 2 * γ * η * (η / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 -
            ‖x k ω - y k ω‖ * ‖w k ω‖ + γ / (2 * η) * ‖w k ω‖ ^ 2) =
            (η * ‖x k ω - y k ω‖ - γ * ‖w k ω‖) ^ 2 := by
          field_simp [hγ_ne, ne_of_gt hη]; ring
        have hge : 0 ≤ 2 * γ * η * (η / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 -
            ‖x k ω - y k ω‖ * ‖w k ω‖ + γ / (2 * η) * ‖w k ω‖ ^ 2) := by
          rw [hid]; exact sq_nonneg _
        exact nonneg_of_mul_nonneg_right hge hpos
      have hquad' : 0 ≤ (1 - γ) * (η / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 -
          ‖x k ω - y k ω‖ * ‖w k ω‖ + γ / (2 * η) * ‖w k ω‖ ^ 2) :=
        mul_nonneg h1mγ hquad
      have hrearr : (1 - γ) * (η / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 -
          ‖x k ω - y k ω‖ * ‖w k ω‖ + γ / (2 * η) * ‖w k ω‖ ^ 2) =
          η * (1 - γ) / (2 * γ) * ‖x k ω - y k ω‖ ^ 2 -
          (1 - γ) * (‖x k ω - y k ω‖ * ‖w k ω‖) +
          (1 - γ) * γ / (2 * η) * ‖w k ω‖ ^ 2 := by ring
      linarith
    -- Upper bound on f (y (k + 1) ω) from L-smoothness
    have hdesc : f (y (k + 1) ω) ≤ f (x k ω) + (L * α ^ 2 / 2 - α) * ‖hk‖ ^ 2 +
        α * ‖w k ω‖ ^ 2 + α * inner ℝ (w k ω) (gradient f (x k ω)) := by
      have hd := descent_lemma hA1 (x k ω) (y (k + 1) ω)
      have hdiff : y (k + 1) ω - x k ω = (-α) • hk := by
        rw [h1, neg_smul]; abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα, inner_smul_right] at hd
      have hinner_gh : inner ℝ (gradient f (x k ω)) hk =
          ‖hk‖ ^ 2 - ‖w k ω‖ ^ 2 - inner ℝ (w k ω) (gradient f (x k ω)) := by
        have hg : gradient f (x k ω) = hk - w k ω := by dsimp [hk]; abel
        have h1' : inner ℝ (gradient f (x k ω)) hk =
            inner ℝ hk hk - inner ℝ (w k ω) hk := by
          conv_lhs => rw [hg]
          rw [inner_sub_left]
        rw [h1', real_inner_self_eq_norm_sq, show hk = gradient f (x k ω) + w k ω from rfl,
          inner_add_right, real_inner_self_eq_norm_sq]
        ring
      rw [hinner_gh] at hd
      nlinarith
    -- Convexity bound on f (x k ω)
    have hconv : f (x k ω) ≤ (1 - γ) * φstarSeq f η γ x0 w x k ω +
        (1 - γ) * pSeq f η α γ w x k ω +
        (1 - γ) * inner ℝ (x k ω - y k ω) (gradient f (x k ω)) + γ * f (x k ω) := by
      have hsc_xy := strongly_convex_quad_lower hA1 (x k ω) (y k ω)
      have hfx_fy : f (x k ω) - f (y k ω) ≤ inner ℝ (x k ω - y k ω) (gradient f (x k ω)) := by
        have hnonneg : 0 ≤ η / 2 * ‖y k ω - x k ω‖ ^ 2 := by positivity
        have hneg : inner ℝ (gradient f (x k ω)) (y k ω - x k ω) =
            -inner ℝ (x k ω - y k ω) (gradient f (x k ω)) := by
          rw [real_inner_comm, ← neg_sub (x k ω) (y k ω), inner_neg_left]
        linarith
      have hih := ih ω
      nlinarith
    -- Drop nonpositive ‖hk‖² term
    have hcoeff_h : L * α ^ 2 / 2 - α + γ ^ 2 / (2 * η) ≤ 0 := by
      have hγ_term : γ ^ 2 / (2 * η) = α / 2 := by
        rw [hγ_sq]; field_simp [ne_of_gt hη]
      rw [hγ_term]
      have hfac : L * α ^ 2 / 2 - α + α / 2 = α * (α * L - 1) / 2 := by ring
      rw [hfac]
      have hnp : α * (α * L - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα) (by linarith)
      linarith
    have hdrop : (L * α ^ 2 / 2 - α + γ ^ 2 / (2 * η)) * ‖hk‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff_h (sq_nonneg _)
    simp only [pSeq]
    linarith

private lemma φxstarSeq_rec {m : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (η γ : ℝ) (x0 xstar : EuclideanSpace ℝ (Fin m)) (w x : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hη : 0 < η) (k : ℕ) (ω : Ω) :
    φxstarSeq f η γ x0 xstar w x (k + 1) ω =
      (1 - γ) * φxstarSeq f η γ x0 xstar w x k ω +
      γ * (f (x k ω) + inner ℝ (xstar - x k ω) (gradient f (x k ω) + w k ω) +
        η / 2 * ‖xstar - x k ω‖ ^ 2) := by
  let hk : EuclideanSpace ℝ (Fin m) := gradient f (x k ω) + w k ω
  let vk : EuclideanSpace ℝ (Fin m) := vSeq f η γ x0 w x k ω
  let vk1 : EuclideanSpace ℝ (Fin m) := vSeq f η γ x0 w x (k + 1) ω
  have hv_def : vk1 - x k ω = (1 - γ) • (vk - x k ω) - (γ / η) • hk := by
    change (1 - γ) • vk + γ • x k ω - (γ / η) • hk - x k ω = _
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]; abel
  have hnorm1 : ‖xstar - vk1‖ ^ 2 =
      ‖xstar - x k ω‖ ^ 2 - 2 * inner ℝ (xstar - x k ω) (vk1 - x k ω) + ‖vk1 - x k ω‖ ^ 2 := by
    have hsplit : xstar - vk1 = (xstar - x k ω) - (vk1 - x k ω) := by abel
    rw [hsplit, norm_sub_sq_real]
  have hinner1 : inner ℝ (xstar - x k ω) (vk1 - x k ω) =
      (1 - γ) * inner ℝ (xstar - x k ω) (vk - x k ω) -
      (γ / η) * inner ℝ (xstar - x k ω) hk := by
    rw [hv_def, inner_sub_right, inner_smul_right, inner_smul_right]
  have hnorm2 : ‖vk1 - x k ω‖ ^ 2 =
      (1 - γ) ^ 2 * ‖vk - x k ω‖ ^ 2 -
      2 * (1 - γ) * (γ / η) * inner ℝ (vk - x k ω) hk +
      (γ / η) ^ 2 * ‖hk‖ ^ 2 := by
    rw [hv_def, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hnorm3 : ‖xstar - vk‖ ^ 2 =
      ‖xstar - x k ω‖ ^ 2 - 2 * inner ℝ (xstar - x k ω) (vk - x k ω) + ‖vk - x k ω‖ ^ 2 := by
    have heq : xstar - vk = (xstar - x k ω) - (vk - x k ω) := by abel
    rw [heq, norm_sub_sq_real]
  have hsym_norm : ‖x k ω - vk‖ ^ 2 = ‖vk - x k ω‖ ^ 2 := by rw [norm_sub_rev]
  simp only [φxstarSeq, φstarSeq]
  change (1 - γ) * φstarSeq f η γ x0 w x k ω + γ * f (x k ω) +
      η * γ * (1 - γ) / 2 * ‖x k ω - vk‖ ^ 2 - γ ^ 2 / (2 * η) * ‖hk‖ ^ 2 +
      γ * (1 - γ) * inner ℝ (vk - x k ω) hk + η / 2 * ‖xstar - vk1‖ ^ 2 =
      (1 - γ) * (φstarSeq f η γ x0 w x k ω + η / 2 * ‖xstar - vk‖ ^ 2) +
      γ * (f (x k ω) + inner ℝ (xstar - x k ω) hk + η / 2 * ‖xstar - x k ω‖ ^ 2)
  rw [hnorm1, hinner1, hnorm2, hsym_norm, hnorm3]
  field_simp [ne_of_gt hη]
  ring

end EstimateSequence

theorem solution {m : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (L η ν α γ β : ℝ) (x0 xstar : EuclideanSpace ℝ (Fin m)) (N : ℕ → ℕ) (hN : ∀ k, 0 < N k)
    (w x y : ℕ → Ω → EuclideanSpace ℝ (Fin m))
    (hA1 : SmoothStronglyConvex f L η) (hmin : ∀ z, f xstar ≤ f z)
    (hw : IsVRNoise μ ℱ w ν N)
    (hα : 0 < α) (hαL : α ≤ 1 / L) (hγ : γ = Real.sqrt (α * η)) (hβ : β = (1 - γ) / (1 + γ))
    (hrun : IsAlg2Run f α β x0 w x y) :
    ∀ k : ℕ, 1 ≤ k →
      ∫⁻ ω, ENNReal.ofReal (f (y k ω) - f xstar) ∂μ ≤
        ENNReal.ofReal ((η + L) * (1 - γ) ^ k / 2 * ‖x0 - xstar‖ ^ 2 +
          ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
            ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ)) := by
  by_cases hm : m = 0
  · subst hm
    intro k _
    have hzero : ∀ ω, f (y k ω) - f xstar = 0 := by
      intro ω; rw [Subsingleton.elim (y k ω) xstar, sub_self]
    simp [hzero]
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hηL : η ≤ L := eta_le_L_of_pos hm_pos hA1
  have hA1' := hA1
  rcases hA1 with ⟨hcd, hL, hlip, hη, hsc⟩
  rcases hw with ⟨hν, hw_prop⟩
  have hrun' := hrun
  rcases hrun with ⟨hx0, hy0, hstep⟩
  have hcont_g : Continuous (gradient f) := gradient_continuous_of_lip hL hlip
  have hgrad_star : gradient f xstar = 0 := gradient_eq_zero_of_isMin hmin
  -- Parameter bounds
  have hαη_pos : 0 < α * η := mul_pos hα hη
  have hαL_le : α * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hαL (le_of_lt hL)
    rwa [one_div_mul_cancel (ne_of_gt hL)] at this
  have hαη_le : α * η ≤ 1 := by nlinarith
  have hγ_pos : 0 < γ := by rw [hγ]; exact Real.sqrt_pos.mpr hαη_pos
  have hγ_sq : γ ^ 2 = α * η := by rw [hγ]; exact Real.sq_sqrt (le_of_lt hαη_pos)
  have hγ_le : γ ≤ 1 := by
    rw [hγ]
    calc Real.sqrt (α * η) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hαη_le
      _ = 1 := Real.sqrt_one
  have h1mγ : 0 ≤ 1 - γ := by linarith
  -- Adaptedness and L² regularity of x_k and y_k
  have hxy_reg : ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (x k) ∧ StronglyMeasurable[ℱ k] (y k) ∧
      MemLp (x k) 2 μ ∧ MemLp (y k) 2 μ := by
    intro k
    induction k with
    | zero =>
      have hx_eq : x 0 = fun _ => x0 := funext hx0
      have hy_eq : y 0 = fun _ => x0 := funext hy0
      rw [hx_eq, hy_eq]
      exact ⟨stronglyMeasurable_const, stronglyMeasurable_const,
        memLp_const x0, memLp_const x0⟩
    | succ k ih =>
      rcases ih with ⟨hx_m, hy_m, hx_lp, hy_lp⟩
      rcases hw_prop k with ⟨hw_m, hw_lp, _, _⟩
      have hx_m' : StronglyMeasurable[ℱ (k + 1)] (x k) := hx_m.mono (ℱ.mono (Nat.le_succ k))
      have hy_m' : StronglyMeasurable[ℱ (k + 1)] (y k) := hy_m.mono (ℱ.mono (Nat.le_succ k))
      have hgx_m' : StronglyMeasurable[ℱ (k + 1)] (fun ω => gradient f (x k ω)) :=
        hcont_g.comp_stronglyMeasurable hx_m'
      have hgx_lp : MemLp (fun ω => gradient f (x k ω)) 2 μ := by
        have hdom : MemLp (fun ω => L * ‖x k ω‖ + L * ‖xstar‖) 2 μ :=
          (hx_lp.norm.const_mul L).add (memLp_const (L * ‖xstar‖))
        refine MemLp.mono' hdom (hgx_m'.mono (ℱ.le (k + 1))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        have h1 := hlip (x k ω) xstar
        rw [hgrad_star, sub_zero] at h1
        calc ‖gradient f (x k ω)‖ ≤ L * ‖x k ω - xstar‖ := h1
          _ ≤ L * (‖x k ω‖ + ‖xstar‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (le_of_lt hL)
          _ = L * ‖x k ω‖ + L * ‖xstar‖ := by ring
      have hy1_eq : y (k + 1) = fun ω => x k ω - α • (gradient f (x k ω) + w k ω) :=
        funext fun ω => (hstep k ω).1
      have hy1_m : StronglyMeasurable[ℱ (k + 1)] (y (k + 1)) := by
        rw [hy1_eq]; exact hx_m'.sub ((hgx_m'.add hw_m).const_smul α)
      have hy1_lp : MemLp (y (k + 1)) 2 μ := by
        rw [hy1_eq]; exact hx_lp.sub ((hgx_lp.add hw_lp).const_smul α)
      have hx1_eq : x (k + 1) = fun ω => y (k + 1) ω + β • (y (k + 1) ω - y k ω) :=
        funext fun ω => (hstep k ω).2
      have hx1_m : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        rw [hx1_eq]; exact hy1_m.add ((hy1_m.sub hy_m').const_smul β)
      have hx1_lp : MemLp (x (k + 1)) 2 μ := by
        rw [hx1_eq]; exact hy1_lp.add ((hy1_lp.sub hy_lp).const_smul β)
      exact ⟨hx1_m, hy1_m, hx1_lp, hy1_lp⟩
  have hgx_reg : ∀ k : ℕ,
      StronglyMeasurable[ℱ k] (fun ω => gradient f (x k ω)) ∧
      MemLp (fun ω => gradient f (x k ω)) 2 μ := by
    intro k
    have hx_m := (hxy_reg k).1
    have hx_lp := (hxy_reg k).2.2.1
    refine ⟨hcont_g.comp_stronglyMeasurable hx_m, ?_⟩
    have hdom : MemLp (fun ω => L * ‖x k ω‖ + L * ‖xstar‖) 2 μ :=
      (hx_lp.norm.const_mul L).add (memLp_const (L * ‖xstar‖))
    refine MemLp.mono' hdom
      ((hcont_g.comp_stronglyMeasurable hx_m).mono (ℱ.le k)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := hlip (x k ω) xstar
    rw [hgrad_star, sub_zero] at h1
    calc ‖gradient f (x k ω)‖ ≤ L * ‖x k ω - xstar‖ := h1
      _ ≤ L * (‖x k ω‖ + ‖xstar‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (le_of_lt hL)
      _ = L * ‖x k ω‖ + L * ‖xstar‖ := by ring
  have hf_int_of_lp : ∀ (u : Ω → EuclideanSpace ℝ (Fin m)), MemLp u 2 μ →
      Integrable (fun ω => f (u ω) - f xstar) μ := by
    intro u hu
    have hcont_f : Continuous f := hcd.continuous
    have hmeas : AEStronglyMeasurable (fun ω => f (u ω) - f xstar) μ :=
      (hcont_f.comp_aestronglyMeasurable hu.aestronglyMeasurable).sub aestronglyMeasurable_const
    have hdom : Integrable (fun ω => L / 2 * ‖u ω - xstar‖ ^ 2) μ :=
      (((hu.sub (memLp_const xstar)).norm).integrable_sq).const_mul (L / 2)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
    have hnonneg : 0 ≤ f (u ω) - f xstar := sub_nonneg.mpr (hmin (u ω))
    have hup : f (u ω) - f xstar ≤ L / 2 * ‖u ω - xstar‖ ^ 2 := by
      have h := descent_lemma hA1' xstar (u ω)
      rw [hgrad_star, inner_zero_left] at h; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact hup
  -- Integrability and expectation bound for φxstarSeq k - f(xstar)
  have hφxstar_int : ∀ k : ℕ, Integrable (fun ω => φxstarSeq f η γ x0 xstar w x k ω - f xstar) μ := by
    intro k
    induction k with
    | zero =>
      have heq : (fun ω => φxstarSeq f η γ x0 xstar w x 0 ω - f xstar) =
          fun _ => f x0 - f xstar + η / 2 * ‖xstar - x0‖ ^ 2 := by
        ext ω; simp [φxstarSeq, φstarSeq, vSeq]; ring
      rw [heq]; exact integrable_const _
    | succ k ih =>
      have heq : (fun ω => φxstarSeq f η γ x0 xstar w x (k + 1) ω - f xstar) = fun ω =>
          (1 - γ) * (φxstarSeq f η γ x0 xstar w x k ω - f xstar) +
          γ * (f (x k ω) - f xstar) +
          γ * inner ℝ (xstar - x k ω) (gradient f (x k ω) + w k ω) +
          γ * (η / 2) * ‖xstar - x k ω‖ ^ 2 := by
        ext ω
        rw [φxstarSeq_rec f η γ x0 xstar w x hη k ω]
        ring
      rw [heq]
      have hx_lp := (hxy_reg k).2.2.1
      have hgx_lp := (hgx_reg k).2
      have hw_lp := (hw_prop k).2.1
      have h1 : Integrable (fun ω => (1 - γ) * (φxstarSeq f η γ x0 xstar w x k ω - f xstar)) μ :=
        ih.const_mul (1 - γ)
      have h2 : Integrable (fun ω => γ * (f (x k ω) - f xstar)) μ :=
        (hf_int_of_lp (x k) hx_lp).const_mul γ
      have h3 : Integrable (fun ω => γ * inner ℝ (xstar - x k ω) (gradient f (x k ω) + w k ω)) μ :=
        (memLp_two_inner_integrable ((memLp_const xstar).sub hx_lp) (hgx_lp.add hw_lp)).const_mul γ
      have h4 : Integrable (fun ω => γ * (η / 2) * ‖xstar - x k ω‖ ^ 2) μ :=
        ((((memLp_const xstar).sub hx_lp).norm).integrable_sq).const_mul (γ * (η / 2))
      exact ((h1.add h2).add h3).add h4
  have hφxstar_exp : ∀ k : ℕ,
      ∫ ω, (φxstarSeq f η γ x0 xstar w x k ω - f xstar) ∂μ ≤
        (η + L) * (1 - γ) ^ k / 2 * ‖x0 - xstar‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      have heq : (fun ω => φxstarSeq f η γ x0 xstar w x 0 ω - f xstar) =
          fun _ => f x0 - f xstar + η / 2 * ‖xstar - x0‖ ^ 2 := by
        ext ω; simp [φxstarSeq, φstarSeq, vSeq]; ring
      rw [heq, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, pow_zero, mul_one]
      have hd := descent_lemma hA1' xstar x0
      rw [hgrad_star, inner_zero_left] at hd
      rw [norm_sub_rev xstar x0]
      linarith
    | succ k ih =>
      have hx_m := (hxy_reg k).1
      have hx_lp := (hxy_reg k).2.2.1
      have hw_lp := (hw_prop k).2.1
      have hw_ce := (hw_prop k).2.2.1
      have hpw : ∀ ω, φxstarSeq f η γ x0 xstar w x (k + 1) ω - f xstar ≤
          (1 - γ) * (φxstarSeq f η γ x0 xstar w x k ω - f xstar) +
          γ * inner ℝ (xstar - x k ω) (w k ω) := by
        intro ω
        rw [φxstarSeq_rec f η γ x0 xstar w x hη k ω]
        have hsc_x := strongly_convex_quad_lower hA1' (x k ω) xstar
        have hh : inner ℝ (xstar - x k ω) (gradient f (x k ω) + w k ω) =
            inner ℝ (gradient f (x k ω)) (xstar - x k ω) + inner ℝ (xstar - x k ω) (w k ω) := by
          rw [inner_add_right, real_inner_comm (xstar - x k ω) (gradient f (x k ω))]
        rw [hh]
        nlinarith
      have hint_w : Integrable (fun ω => γ * inner ℝ (xstar - x k ω) (w k ω)) μ :=
        (memLp_two_inner_integrable ((memLp_const xstar).sub hx_lp) hw_lp).const_mul γ
      have hzero_w : ∫ ω, inner ℝ (xstar - x k ω) (w k ω) ∂μ = 0 :=
        integral_inner_eq_zero_of_condExp_zero (ℱ.le k)
          (stronglyMeasurable_const.sub hx_m) ((memLp_const xstar).sub hx_lp) hw_lp hw_ce
      have hstep_int : ∫ ω, (φxstarSeq f η γ x0 xstar w x (k + 1) ω - f xstar) ∂μ ≤
          (1 - γ) * ∫ ω, (φxstarSeq f η γ x0 xstar w x k ω - f xstar) ∂μ := by
        calc ∫ ω, (φxstarSeq f η γ x0 xstar w x (k + 1) ω - f xstar) ∂μ
            ≤ ∫ ω, ((1 - γ) * (φxstarSeq f η γ x0 xstar w x k ω - f xstar) +
                γ * inner ℝ (xstar - x k ω) (w k ω)) ∂μ :=
              integral_mono (hφxstar_int (k + 1)) (((hφxstar_int k).const_mul _).add hint_w) hpw
          _ = (1 - γ) * ∫ ω, (φxstarSeq f η γ x0 xstar w x k ω - f xstar) ∂μ +
                γ * ∫ ω, inner ℝ (xstar - x k ω) (w k ω) ∂μ := by
              rw [integral_add ((hφxstar_int k).const_mul _) hint_w,
                integral_const_mul, integral_const_mul]
          _ = (1 - γ) * ∫ ω, (φxstarSeq f η γ x0 xstar w x k ω - f xstar) ∂μ := by
              rw [hzero_w, mul_zero, add_zero]
      calc ∫ ω, (φxstarSeq f η γ x0 xstar w x (k + 1) ω - f xstar) ∂μ
          ≤ (1 - γ) * ∫ ω, (φxstarSeq f η γ x0 xstar w x k ω - f xstar) ∂μ := hstep_int
        _ ≤ (1 - γ) * ((η + L) * (1 - γ) ^ k / 2 * ‖x0 - xstar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih h1mγ
        _ = (η + L) * (1 - γ) ^ (k + 1) / 2 * ‖x0 - xstar‖ ^ 2 := by rw [pow_succ]; ring
  -- Integrability and expectation bound for pSeq k
  have hp_int : ∀ k : ℕ, Integrable (pSeq f η α γ w x k) μ := by
    intro k
    induction k with
    | zero => exact integrable_zero _ _ _
    | succ k ih =>
      have hw_lp := (hw_prop k).2.1
      have hgx_lp := (hgx_reg k).2
      have h1 : Integrable (fun ω => (1 - γ) * pSeq f η α γ w x k ω) μ := ih.const_mul _
      have h2 : Integrable (fun ω => (α + (1 - γ) * γ / (2 * η)) * ‖w k ω‖ ^ 2) μ :=
        hw_lp.norm.integrable_sq.const_mul _
      have h3 : Integrable (fun ω => α * inner ℝ (w k ω) (gradient f (x k ω))) μ :=
        (memLp_two_inner_integrable hw_lp hgx_lp).const_mul _
      exact (h1.add h2).add h3
  have hp_exp : ∀ k : ℕ,
      ∫ ω, pSeq f η α γ w x k ω ∂μ ≤ ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
        ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ) := by
    intro k
    induction k with
    | zero => simp [pSeq]
    | succ k ih =>
      have hw_lp := (hw_prop k).2.1
      have hw_ce := (hw_prop k).2.2.1
      have hw_var := (hw_prop k).2.2.2
      have hgx_m := (hgx_reg k).1
      have hgx_lp := (hgx_reg k).2
      have h1 : Integrable (fun ω => (1 - γ) * pSeq f η α γ w x k ω) μ := (hp_int k).const_mul _
      have h2 : Integrable (fun ω => (α + (1 - γ) * γ / (2 * η)) * ‖w k ω‖ ^ 2) μ :=
        hw_lp.norm.integrable_sq.const_mul _
      have h3 : Integrable (fun ω => α * inner ℝ (w k ω) (gradient f (x k ω))) μ :=
        (memLp_two_inner_integrable hw_lp hgx_lp).const_mul _
      have hcross : ∫ ω, inner ℝ (w k ω) (gradient f (x k ω)) ∂μ = 0 := by
        have hcomm : (fun ω => inner ℝ (w k ω) (gradient f (x k ω))) =
            fun ω => inner ℝ (gradient f (x k ω)) (w k ω) := by
          ext ω; exact real_inner_comm _ _
        rw [hcomm]
        exact integral_inner_eq_zero_of_condExp_zero (ℱ.le k) hgx_m hgx_lp hw_lp hw_ce
      have hvar : ∫ ω, ‖w k ω‖ ^ 2 ∂μ ≤ ν ^ 2 / (N k : ℝ) :=
        integral_norm_sq_le_of_condExp_le (ℱ.le k) hw_lp hw_var
      have hcoeff_nonneg : 0 ≤ α + (1 - γ) * γ / (2 * η) := by positivity
      have h12 : Integrable (fun ω => (1 - γ) * pSeq f η α γ w x k ω +
          (α + (1 - γ) * γ / (2 * η)) * ‖w k ω‖ ^ 2) μ := h1.add h2
      have hexp_eq : ∫ ω, pSeq f η α γ w x (k + 1) ω ∂μ =
          (1 - γ) * ∫ ω, pSeq f η α γ w x k ω ∂μ +
          (α + (1 - γ) * γ / (2 * η)) * ∫ ω, ‖w k ω‖ ^ 2 ∂μ := by
        change ∫ ω, ((1 - γ) * pSeq f η α γ w x k ω +
            (α + (1 - γ) * γ / (2 * η)) * ‖w k ω‖ ^ 2 +
            α * inner ℝ (w k ω) (gradient f (x k ω))) ∂μ = _
        rw [integral_add h12 h3, integral_add h1 h2,
          integral_const_mul, integral_const_mul, integral_const_mul, hcross, mul_zero, add_zero]
      rw [hexp_eq]
      have hsum_id : ∑ i ∈ Finset.range (k + 1), (1 - γ) ^ i / (N (k + 1 - 1 - i) : ℝ) =
          1 / (N k : ℝ) + (1 - γ) * ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero]
        rw [add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        have hidx : k - (i + 1) = k - 1 - i := by omega
        rw [hidx, pow_succ']
        ring
      rw [hsum_id]
      have hterm1 : (1 - γ) * ∫ ω, pSeq f η α γ w x k ω ∂μ ≤
          (1 - γ) * (ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
            ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ)) :=
        mul_le_mul_of_nonneg_left ih h1mγ
      have hterm2 : (α + (1 - γ) * γ / (2 * η)) * ∫ ω, ‖w k ω‖ ^ 2 ∂μ ≤
          (α + (1 - γ) * γ / (2 * η)) * (ν ^ 2 / (N k : ℝ)) :=
        mul_le_mul_of_nonneg_left hvar hcoeff_nonneg
      linarith [show ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
          (1 / (N k : ℝ) + (1 - γ) * ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ)) =
          (1 - γ) * (ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
            ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ)) +
          (α + (1 - γ) * γ / (2 * η)) * (ν ^ 2 / (N k : ℝ)) by ring]
  -- Combine all bounds for any k ≥ 1
  have hfy_le := fy_le_φstarSeq_add_pSeq f L η α γ β x0 w x y hA1' hα hαL_le hγ_pos hγ_le
    hγ_sq hβ hrun'
  intro k _
  have hfy_int : Integrable (fun ω => f (y k ω) - f xstar) μ :=
    hf_int_of_lp (y k) (hxy_reg k).2.2.2
  have hfy_nonneg : ∀ ω, 0 ≤ f (y k ω) - f xstar := fun ω => sub_nonneg.mpr (hmin (y k ω))
  rw [← ofReal_integral_eq_lintegral_ofReal hfy_int (Filter.Eventually.of_forall hfy_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  have hpw_comb : ∀ ω, f (y k ω) - f xstar ≤
      (φxstarSeq f η γ x0 xstar w x k ω - f xstar) + pSeq f η α γ w x k ω := by
    intro ω
    have h1 := hfy_le k ω
    have h2 : φstarSeq f η γ x0 w x k ω ≤ φxstarSeq f η γ x0 xstar w x k ω := by
      dsimp [φxstarSeq]
      have : 0 ≤ η / 2 * ‖xstar - vSeq f η γ x0 w x k ω‖ ^ 2 := by positivity
      linarith
    linarith
  calc ∫ ω, (f (y k ω) - f xstar) ∂μ
      ≤ ∫ ω, ((φxstarSeq f η γ x0 xstar w x k ω - f xstar) + pSeq f η α γ w x k ω) ∂μ :=
        integral_mono hfy_int ((hφxstar_int k).add (hp_int k)) hpw_comb
    _ = ∫ ω, (φxstarSeq f η γ x0 xstar w x k ω - f xstar) ∂μ +
          ∫ ω, pSeq f η α γ w x k ω ∂μ :=
        integral_add (hφxstar_int k) (hp_int k)
    _ ≤ (η + L) * (1 - γ) ^ k / 2 * ‖x0 - xstar‖ ^ 2 +
        ν ^ 2 * (α + (1 - γ) * γ / (2 * η)) *
          ∑ i ∈ Finset.range k, (1 - γ) ^ i / (N (k - 1 - i) : ℝ) :=
        add_le_add (hφxstar_exp k) (hp_exp k)
