-- Prove2me | solution 1 for CubicRegNewton.LocalQuad.eq_3_9_step_bound
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:18:11.784568+00:00
-- url     : https://prove2.me/submissions/14ea1fe4-7839-4b82-aae9-900d4733873a

import Mathlib
import Definitions.hex_66.hex_10.Def_CubicRegNewton_LocalQuad_StandingAssumptions
import Definitions.hex_01.hex_03.Def_CubicRegNewton_LocalQuad_cubicModel
import Definitions.hex_a2.hex_4f.Def_CubicRegNewton_LocalQuad_lamMin

open scoped InnerProductSpace

open CubicRegNewton.LocalQuad

namespace P2M_036ce4f9

/-- The Hessian at a point of `F` is symmetric. -/
lemma hess_symm {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f'' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hS : StandingAssumptions F f f' f'' L x₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ F) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪f'' x v, w⟫_ℝ = ⟪f'' x w, v⟫_ℝ := by
  have hne : (interior F).Nonempty := ⟨x₀, hS.x₀_mem_interior⟩
  let Φ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  have hf : ∀ y ∈ interior F, HasFDerivAt f (Φ (f' y)) y := by
    intro y hy
    have h1 := hasGradientWithinAt_iff_hasFDerivWithinAt.mp (hS.hasGradient y (interior_subset hy))
    have h2 : HasFDerivWithinAt f (Φ (f' y)) F y := by
      have : (InnerProductSpace.toDual ℝ _ (f' y)) = Φ (f' y) := by
        ext z; simp only [InnerProductSpace.toDual_apply_apply]; rfl
      rw [← this]; exact h1
    exact h2.hasFDerivAt (mem_interior_iff_mem_nhds.mp hy)
  have hx2 : HasFDerivWithinAt (fun y => Φ (f' y)) (Φ.comp (f'' x)) (interior F) x := by
    have h1 := (hS.hasHessian x hx).mono interior_subset
    exact Φ.hasFDerivAt.comp_hasFDerivWithinAt x h1
  have := hS.convex.second_derivative_within_at_symmetric hne hf hx hx2 v w
  exact this

end P2M_036ce4f9

open P2M_036ce4f9 in
theorem solution {n : ℕ} {F : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {f' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {f'' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hS : StandingAssumptions F f f' f'' L x₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ F)
    (hpdx : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → 0 < ⟪f'' x u, u⟫_ℝ)
    {M : ℝ} (hM : 0 < M)
    {T : EuclideanSpace ℝ (Fin n)} (hT : IsMinOn (cubicModel f' f'' M x) Set.univ T) :
    ‖T - x‖ =
        ‖Ring.inverse (f'' x + (‖T - x‖ * (M / 2)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (f' x)‖ ∧
      ‖Ring.inverse (f'' x + (‖T - x‖ * (M / 2)) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) (f' x)‖ ≤
        ‖f' x‖ / lamMin (f'' x) := by
  set H := f'' x with hH
  set g := f' x with hg
  set d := T - x with hd
  set s := ‖d‖ * (M / 2) with hs
  set A := H + s • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) with hA
  have hsym : ∀ v w, ⟪H v, w⟫_ℝ = ⟪H w, v⟫_ℝ := hess_symm hS hx
  have hs0 : 0 ≤ s := by positivity
  -- first-order condition
  have hfoc : ∀ u : EuclideanSpace ℝ (Fin n),
      ⟪g, u⟫_ℝ + (1 / 2) * (⟪H u, d⟫_ℝ + ⟪H d, u⟫_ℝ) + M / 6 * (3 * ‖d‖ * ⟪d, u⟫_ℝ) = 0 := by
    intro u
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t => d + t • u
    have hγ : HasDerivAt γ u 0 := by
      have h := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add d
      rw [one_smul] at h
      exact h
    have hγ0 : γ 0 = d := by simp [γ]
    let φ : ℝ → ℝ := fun t =>
      ⟪g, γ t⟫_ℝ + (1 / 2) * ⟪H (γ t), γ t⟫_ℝ + M / 6 * ‖γ t‖ ^ (3:ℝ)
    have hφ : ∀ t, φ t = cubicModel f' f'' M x (T + t • u) := by
      intro t
      simp only [φ, γ, cubicModel, hd, Real.rpow_ofNat]
      rw [show T + t • u - x = T - x + t • u by abel]
    have ha : HasDerivAt (fun t => ⟪g, γ t⟫_ℝ) (⟪g, u⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin n)), γ 0⟫_ℝ) 0 :=
      (hasDerivAt_const (0:ℝ) g).inner ℝ hγ
    have hHγ : HasDerivAt (fun t => H (γ t)) (H u) 0 := H.hasFDerivAt.comp_hasDerivAt 0 hγ
    have hb : HasDerivAt (fun t => ⟪H (γ t), γ t⟫_ℝ) (⟪H (γ 0), u⟫_ℝ + ⟪H u, γ 0⟫_ℝ) 0 :=
      hHγ.inner ℝ hγ
    have hc : HasDerivAt (fun t => ‖γ t‖ ^ (3:ℝ))
        ((((3:ℝ) * ‖γ 0‖ ^ ((3:ℝ) - 2)) • innerSL ℝ (γ 0)) u) 0 :=
      (hasFDerivAt_norm_rpow (γ 0) (by norm_num : (1:ℝ) < 3)).comp_hasDerivAt 0 hγ
    have hall : HasDerivAt φ (⟪g, u⟫_ℝ + ⟪(0 : EuclideanSpace ℝ (Fin n)), γ 0⟫_ℝ +
        (1 / 2) * (⟪H (γ 0), u⟫_ℝ + ⟪H u, γ 0⟫_ℝ) +
        M / 6 * ((((3:ℝ) * ‖γ 0‖ ^ ((3:ℝ) - 2)) • innerSL ℝ (γ 0)) u)) 0 :=
      (ha.add (hb.const_mul (1 / 2))).add (hc.const_mul (M / 6))
    have hmin : IsLocalMin φ 0 := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      rw [hφ, hφ, zero_smul, add_zero]
      exact isMinOn_iff.mp hT _ (Set.mem_univ _)
    have h0 := hmin.hasDerivAt_eq_zero hall
    rw [hγ0] at h0
    simp only [inner_zero_left, add_zero, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
      smul_eq_mul] at h0
    rw [show (3:ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h0
    linear_combination h0 + (1 / 2) * hsym d u - (1 / 2) * hsym d u
  have hAh : A d = -g := by
    have key : ∀ u, ⟪g + H d + s • d, u⟫_ℝ = 0 := by
      intro u
      have h1 := hfoc u
      rw [hsym u d] at h1
      rw [inner_add_left, inner_add_left, real_inner_smul_left, hs]
      linear_combination h1
    have hv : g + H d + s • d = 0 := inner_self_eq_zero.mp (key _)
    have : A d = H d + s • d := by
      simp [hA]
    rw [this]
    linear_combination (norm := module) hv
  -- A is a unit
  have hApos : ∀ v, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ := by
    intro v hv
    have h1 := hpdx v hv
    have h2 : ⟪A v, v⟫_ℝ = ⟪H v, v⟫_ℝ + s * ‖v‖ ^ 2 := by
      simp [hA, inner_add_left, real_inner_smul_left]
    rw [h2]
    positivity
  have hinj : Function.Injective A := by
    intro v w hvw
    by_contra hne
    have h1 := hApos (v - w) (sub_ne_zero.mpr hne)
    rw [map_sub, hvw, sub_self, inner_zero_left] at h1
    exact lt_irrefl 0 h1
  have hAunit : IsUnit A := by
    let e := (LinearEquiv.ofInjectiveEndo
      (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) hinj).toContinuousLinearEquiv
    have hAe : ∀ v, e v = A v := fun v => rfl
    refine ⟨⟨A, (e.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)), ?_, ?_⟩, rfl⟩
    · ext1 v
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.one_apply]
      rw [← hAe, ContinuousLinearEquiv.apply_symm_apply]
    · ext1 v
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearMap.one_apply]
      rw [← hAe, ContinuousLinearEquiv.symm_apply_apply]
  have hinv : Ring.inverse A g = -d := by
    have h1 : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hAunit
    have h2 := congrArg (fun B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => B d) h1
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, hAh, map_neg] at h2
    rw [← h2, neg_neg]
  have hsph : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, (u : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    intro u hu
    have := mem_sphere_zero_iff_norm.mp u.2
    rw [hu, norm_zero] at this
    exact zero_ne_one this
  have hlam0 : 0 ≤ lamMin H := by
    unfold lamMin
    apply Real.iInf_nonneg
    intro u
    exact (hpdx u (hsph u)).le
  have hbdd : BddBelow (Set.range (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 =>
      ⟪H u, u⟫_ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hpdx u (hsph u)).le
  have hquad : ∀ v, lamMin H * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have h1 : lamMin H ≤ ⟪H (‖v‖⁻¹ • v), ‖v‖⁻¹ • v⟫_ℝ := ciInf_le hbdd ⟨_, hu⟩
    rw [map_smul, real_inner_smul_left, real_inner_smul_right] at h1
    have : ‖v‖⁻¹ * (‖v‖⁻¹ * ⟪H v, v⟫_ℝ) = ⟪H v, v⟫_ℝ / ‖v‖ ^ 2 := by field_simp
    rw [this, le_div_iff₀ (by positivity)] at h1
    exact h1
  have hlampos : d ≠ 0 → 0 < lamMin H := by
    intro hd0
    have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    have hu : ‖d‖⁻¹ • d ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hdn.ne']
    have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin n) => ⟪H u, u⟫_ℝ)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      apply Continuous.continuousOn
      fun_prop
    obtain ⟨u0, hu0, hmin⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
      ⟨_, hu⟩ hcont
    have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := ⟨⟨_, hu⟩⟩
    have h1 : ⟪H u0, u0⟫_ℝ ≤ lamMin H := by
      unfold lamMin
      apply le_ciInf
      intro u
      exact isMinOn_iff.mp hmin u u.2
    have hu0ne : u0 ≠ 0 := by
      intro h0
      have := mem_sphere_zero_iff_norm.mp hu0
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    exact lt_of_lt_of_le (hpdx u0 hu0ne) h1
  rw [hinv, norm_neg]
  refine ⟨rfl, ?_⟩
  by_cases hd0 : d = 0
  · rw [hd0, norm_zero]
    exact div_nonneg (norm_nonneg _) hlam0
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  have hl := hlampos hd0
  rw [le_div_iff₀ hl]
  have h1 : ⟪A d, d⟫_ℝ = ⟪H d, d⟫_ℝ + s * ‖d‖ ^ 2 := by
    simp [hA, inner_add_left, real_inner_smul_left]
  have h2 : ⟪A d, d⟫_ℝ ≤ ‖g‖ * ‖d‖ := by
    rw [hAh, inner_neg_left]
    have h3 := abs_real_inner_le_norm g d
    have h4 := neg_abs_le ⟪g, d⟫_ℝ
    linarith
  have h3 := hquad d
  have h4 : lamMin H * ‖d‖ ^ 2 ≤ ‖g‖ * ‖d‖ := by
    nlinarith [mul_nonneg hs0 (sq_nonneg ‖d‖)]
  have h5 : lamMin H * ‖d‖ * ‖d‖ ≤ ‖g‖ * ‖d‖ := by
    calc lamMin H * ‖d‖ * ‖d‖ = lamMin H * ‖d‖ ^ 2 := by ring
      _ ≤ ‖g‖ * ‖d‖ := h4
  have h6 := le_of_mul_le_mul_right h5 hdpos
  linarith
