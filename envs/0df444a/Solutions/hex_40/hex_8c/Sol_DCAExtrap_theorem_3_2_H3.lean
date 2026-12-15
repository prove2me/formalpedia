-- Prove2me | solution 1 for DCAExtrap.theorem_3_2_H3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:16:20.251657+00:00
-- url     : https://prove2.me/submissions/7dd10042-63c2-4450-9358-4af6bdd1d3e1

import Mathlib
import Definitions.hex_ff.hex_8b.Def_DCAExtrap_Assumption1
import Definitions.hex_3c.hex_73.Def_DCAExtrap_IsDCAeRun
import Definitions.hex_bf.hex_5b.Def_DCAExtrap_lyapunov
import Definitions.hex_ea.hex_39.Def_DCAExtrap_zseq

open Filter Topology
open scoped InnerProductSpace
open DCAExtrap

lemma tangent_ineq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} {y g : E} (hψ : ConvexOn ℝ Set.univ ψ) (hg : HasGradientAt ψ g y) (u : E) :
    ψ y + ⟪g, u - y⟫_ℝ ≤ ψ u := by
  have hc : ConvexOn ℝ Set.univ (fun t : ℝ => ψ (AffineMap.lineMap y u t)) := by
    have := hψ.comp_affineMap (AffineMap.lineMap y u : ℝ →ᵃ[ℝ] E)
    exact this
  have hl : HasDerivAt (fun t : ℝ => (AffineMap.lineMap y u t : E)) (u - y) 0 := by
    have : (fun t : ℝ => (AffineMap.lineMap y u t : E)) = fun t => y + t • (u - y) := by
      funext t; simp [AffineMap.lineMap_apply, add_comm]
    rw [this]
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (u - y)).const_add y
  have h0 : (AffineMap.lineMap y u (0:ℝ) : E) = y := by simp
  have hd : HasDerivAt (fun t : ℝ => ψ (AffineMap.lineMap y u t)) ⟪g, u - y⟫_ℝ 0 := by
    have hF : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E g) (AffineMap.lineMap y u (0:ℝ) : E) := by
      rw [h0]; exact hg.hasFDerivAt
    have := hF.comp_hasDerivAt (0:ℝ) hl
    have e : ⟪g, u - y⟫_ℝ = ((InnerProductSpace.toDual ℝ E) g) (u - y) := by simp
    rw [e]
    exact this
  have := hc.le_slope_of_hasDerivAt (x := 0) (y := 1) (Set.mem_univ _) (Set.mem_univ _) one_pos hd
  simp [slope_def_field] at this
  linarith

lemma line_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ : E → ℝ} {y g : E} (hg : HasGradientAt ψ g y) (u : E) :
    HasDerivAt (fun t : ℝ => ψ (y + t • (u - y))) ⟪g, u - y⟫_ℝ 0 := by
  have hl : HasDerivAt (fun t : ℝ => y + t • (u - y)) (u - y) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (u - y)).const_add y
  have hF : HasFDerivAt ψ (InnerProductSpace.toDual ℝ E g) (y + (0:ℝ) • (u - y)) := by
    simpa using hg.hasFDerivAt
  have := hF.comp_hasDerivAt (0:ℝ) hl
  have e : ⟪g, u - y⟫_ℝ = ((InnerProductSpace.toDual ℝ E) g) (u - y) := by simp
  rw [e]
  exact this

lemma hasGrad_normsq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (y : E) : HasGradientAt (fun x : E => ‖x‖ ^ 2) ((2:ℝ) • y) y := by
  have := (hasStrictFDerivAt_norm_sq (F := E) y).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : InnerProductSpace.toDual ℝ E ((2:ℝ) • y) = (2:ℝ) • innerSL ℝ y := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [e]
  have e3 : (2:ℕ) • innerSL ℝ y = (2:ℝ) • innerSL ℝ y := by simp [two_smul]
  rw [e3] at this
  exact this

lemma breg_strong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {φ : E → ℝ} {ρ : ℝ} (hd : Differentiable ℝ φ) (hs : StrongConvexOn Set.univ ρ φ) (u y : E) :
    ρ / 2 * ‖u - y‖ ^ 2 ≤ bregman φ u y := by
  have hc := (strongConvexOn_iff_convex.1 hs)
  have hg : HasGradientAt (fun x => φ x - ρ / 2 * ‖x‖ ^ 2) (gradient φ y - (ρ / 2) • ((2:ℝ) • y)) y := by
    have := (hd y).hasGradientAt.sub ((hasGrad_normsq y).const_smul (ρ / 2))
    have e : InnerProductSpace.toDual ℝ E (gradient φ y - (ρ / 2) • ((2:ℝ) • y)) =
        InnerProductSpace.toDual ℝ E (gradient φ y) - (ρ / 2) • InnerProductSpace.toDual ℝ E ((2:ℝ) • y) := by
      simp [map_sub, map_smul]
    rw [hasGradientAt_iff_hasFDerivAt, e]
    exact this
  have := tangent_ineq hc hg u
  unfold bregman
  have e1 : ‖u - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real u y
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, real_inner_self_eq_norm_sq] at this ⊢
  simp only [smul_eq_mul, conj_trivial] at this
  have e2 := real_inner_comm y u
  rw [e1]
  rw [real_inner_comm u y] at this
  nlinarith [this]

lemma objG_real {E : Type*} {g : E → EReal} {φ : E → ℝ} {L : ℝ} {u : E} {r : ℝ} (hr : g u = (r : ℝ))
    (s : ℝ) : objG φ g L u - ((s : ℝ) : EReal) = ((L * φ u + r - s : ℝ) : EReal) := by
  unfold objG; rw [hr]; norm_cast

lemma objG_top {E : Type*} {g : E → EReal} {φ : E → ℝ} {L : ℝ} {u : E} (hr : g u = ⊤)
    (s : ℝ) : objG φ g L u - ((s : ℝ) : EReal) = ⊤ := by
  unfold objG; rw [hr]
  rw [EReal.coe_add_top]; exact EReal.top_sub_coe s

lemma subgrad_of_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {g : E → EReal} (hg : TensorAHPE.IsProperClosedConvex g) {φ : E → ℝ} {L : ℝ} {c x p : E}
    (hp : HasGradientAt φ p x)
    (hmin : IsMinOn (fun u => objG φ g L u - ((⟪c, u⟫_ℝ : ℝ) : EReal)) Set.univ x) :
    g x ≠ ⊤ ∧ ∀ u, g x + ((⟪c - L • p, u - x⟫_ℝ : ℝ) : EReal) ≤ g u := by
  have hmin' : ∀ u, objG φ g L x - ((⟪c, x⟫_ℝ : ℝ) : EReal) ≤ objG φ g L u - ((⟪c, u⟫_ℝ : ℝ) : EReal) :=
    fun u => hmin (Set.mem_univ u)
  obtain ⟨u0, hu0⟩ := hg.2.1
  have hbot := hg.1
  have hgx : g x ≠ ⊤ := by
    intro hx
    obtain ⟨r, hr⟩ : ∃ r : ℝ, g u0 = (r : ℝ) := ⟨(g u0).toReal, (EReal.coe_toReal hu0 (hbot u0)).symm⟩
    have h1 := hmin' u0
    rw [objG_top hx, objG_real hr] at h1
    exact absurd (top_le_iff.1 h1) (EReal.coe_ne_top _)
  refine ⟨hgx, fun u => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, g x = (b : ℝ) := ⟨(g x).toReal, (EReal.coe_toReal hgx (hbot x)).symm⟩
  by_cases hu : g u = ⊤
  · rw [hu]; exact le_top
  obtain ⟨a, ha⟩ : ∃ a : ℝ, g u = (a : ℝ) := ⟨(g u).toReal, (EReal.coe_toReal hu (hbot u)).symm⟩
  rw [hb, ha]
  norm_cast
  -- real claim
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ L * (φ (x + t • (u - x)) - φ x) + t * (a - b) - t * ⟪c, u - x⟫_ℝ := by
    intro t ht0 ht1
    have hmem : ((1 - t) • (x, b) + t • (u, a) : E × ℝ) ∈ {q : E × ℝ | g q.1 ≤ (q.2 : EReal)} := by
      apply hg.2.2.2
      · show g x ≤ (b : EReal); rw [hb]
      · show g u ≤ (a : EReal); rw [ha]
      · linarith
      · exact ht0.le
      · ring
    simp only [Set.mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmem
    have hut : (1 - t) • x + t • u = x + t • (u - x) := by
      rw [smul_sub]; module
    rw [hut] at hmem
    set ut := x + t • (u - x) with hutdef
    set rt : ℝ := (1 - t) * b + t * a with hrt
    have hne : g ut ≠ ⊤ := fun h => by rw [h] at hmem; exact absurd (top_le_iff.1 hmem) (EReal.coe_ne_top _)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, g ut = (m : ℝ) := ⟨(g ut).toReal, (EReal.coe_toReal hne (hbot ut)).symm⟩
    rw [hm] at hmem
    have hmr : m ≤ rt := by exact_mod_cast hmem
    have h1 := hmin' ut
    rw [objG_real hb, objG_real hm] at h1
    have h2 : L * φ x + b - ⟪c, x⟫_ℝ ≤ L * φ ut + m - ⟪c, ut⟫_ℝ := by exact_mod_cast h1
    have h3 : ⟪c, ut⟫_ℝ = ⟪c, x⟫_ℝ + t * ⟪c, u - x⟫_ℝ := by
      rw [hutdef, inner_add_right, inner_smul_right]
    rw [h3] at h2
    have : rt = b + t * (a - b) := by rw [hrt]; ring
    nlinarith
  have hlim := (line_deriv hp u).tendsto_slope_zero_right
  have hlim2 : Tendsto (fun t : ℝ => L * (t⁻¹ * (φ (x + t • (u - x)) - φ x)) + (a - b) - ⟪c, u - x⟫_ℝ)
      (𝓝[>] 0) (𝓝 (L * ⟪p, u - x⟫_ℝ + (a - b) - ⟪c, u - x⟫_ℝ)) := by
    have := ((hlim.const_mul L).add_const (a - b)).sub_const ⟪c, u - x⟫_ℝ
    simpa using this
  have hge : 0 ≤ L * ⟪p, u - x⟫_ℝ + (a - b) - ⟪c, u - x⟫_ℝ := by
    refine ge_of_tendsto hlim2 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    have := key t ht.1 ht.2.le
    have e : L * (t⁻¹ * (φ (x + t • (u - x)) - φ x)) + (a - b) - ⟪c, u - x⟫_ℝ
        = t⁻¹ * (L * (φ (x + t • (u - x)) - φ x) + t * (a - b) - t * ⟪c, u - x⟫_ℝ) := by
      field_simp [ht.1.ne']
    rw [e]
    exact mul_nonneg (inv_nonneg.2 ht.1.le) this
  rw [inner_sub_left, inner_smul_left]
  simp
  linarith

lemma step_alg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w x' y ξ P Q R : E) (fw fx' fy hw hx' a b φw φx' φy L l : ℝ)
    (F1 : b + ⟪L • P - Q + ξ - L • R, w - x'⟫_ℝ ≤ a)
    (F2 : hw + ⟪ξ, x' - w⟫_ℝ ≤ hx')
    (F3 : fx' - fy - ⟪Q, x' - y⟫_ℝ ≤ L * (φx' - (φy + ⟪P, x' - y⟫_ℝ)))
    (F4 : -(l * (φw - (φy + ⟪P, w - y⟫_ℝ))) ≤ fw - fy - ⟪Q, w - y⟫_ℝ) :
    fx' + b - hx' + L * (φw - (φx' + ⟪R, w - x'⟫_ℝ)) ≤
      fw + a - hw + (L + l) * (φw - (φy + ⟪P, w - y⟫_ℝ)) := by
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right] at F1 F2 F3 F4 ⊢
  simp only [conj_trivial] at F1 F2 F3 F4 ⊢
  have e1 : ⟪ξ, x'⟫_ℝ - ⟪ξ, w⟫_ℝ = -(⟪ξ, w⟫_ℝ - ⟪ξ, x'⟫_ℝ) := by ring
  nlinarith [F1, F2, F3, F4]

lemma hasGrad_sub' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ1 ψ2 : E → ℝ} {p q y : E} (a b : ℝ) (h1 : HasGradientAt ψ1 p y) (h2 : HasGradientAt ψ2 q y) :
    HasGradientAt (fun x => a * ψ1 x - b * ψ2 x) (a • p - b • q) y := by
  have := (h1.hasFDerivAt.const_smul a).sub (h2.hasFDerivAt.const_smul b)
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : InnerProductSpace.toDual ℝ E (a • p - b • q) =
      a • InnerProductSpace.toDual ℝ E p - b • InnerProductSpace.toDual ℝ E q := by
    simp [map_sub, map_smul]
  rw [e]
  exact this

lemma hasGrad_add' {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ψ1 ψ2 : E → ℝ} {p q y : E} (a b : ℝ) (h1 : HasGradientAt ψ1 p y) (h2 : HasGradientAt ψ2 q y) :
    HasGradientAt (fun x => a * ψ1 x + b * ψ2 x) (a • p + b • q) y := by
  have := (h1.hasFDerivAt.const_smul a).add (h2.hasFDerivAt.const_smul b)
  rw [hasGradientAt_iff_hasFDerivAt]
  have e : InnerProductSpace.toDual ℝ E (a • p + b • q) =
      a • InnerProductSpace.toDual ℝ E p + b • InnerProductSpace.toDual ℝ E q := by
    simp [map_add, map_smul]
  rw [e]
  exact this

section main
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}

lemma f_up (hA1 : Assumption1 f g h φ L l) (u y : E) :
    f u - f y - ⟪gradient f y, u - y⟫_ℝ ≤ L * bregman φ u y := by
  have hfd : Differentiable ℝ f := hA1.f_contDiff.differentiable (by norm_num)
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable (by norm_num)
  have hg : HasGradientAt (fun x => L * φ x - 1 * f x) (L • gradient φ y - (1:ℝ) • gradient f y) y :=
    hasGrad_sub' L 1 (hφd y).hasGradientAt (hfd y).hasGradientAt
  have hc : ConvexOn ℝ Set.univ (fun x => L * φ x - 1 * f x) := by simpa using hA1.convex_Lφ_sub_f
  have := tangent_ineq hc hg u
  unfold bregman
  simp only [inner_sub_left, smul_eq_mul, inner_smul_left, conj_trivial] at this ⊢
  linarith

lemma f_low (hA1 : Assumption1 f g h φ L l) (u y : E) :
    -(l * bregman φ u y) ≤ f u - f y - ⟪gradient f y, u - y⟫_ℝ := by
  have hfd : Differentiable ℝ f := hA1.f_contDiff.differentiable (by norm_num)
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable (by norm_num)
  have hg : HasGradientAt (fun x => l * φ x + 1 * f x) (l • gradient φ y + (1:ℝ) • gradient f y) y :=
    hasGrad_add' l 1 (hφd y).hasGradientAt (hfd y).hasGradientAt
  have hc : ConvexOn ℝ Set.univ (fun x => l * φ x + 1 * f x) := by simpa using hA1.convex_lφ_add_f
  have := tangent_ineq hc hg u
  unfold bregman
  simp only [inner_add_left, smul_eq_mul, inner_smul_left, conj_trivial] at this ⊢
  linarith

lemma opt_step (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) (k : ℕ) :
    g (x (k + 1)) ≠ ⊤ ∧ ∀ u, g (x (k + 1)) +
      ((⟪L • gradient φ (extrap x β k) - gradient f (extrap x β k) + ξ k
          - L • gradient φ (x (k + 1)), u - x (k + 1)⟫_ℝ : ℝ) : EReal) ≤ g u := by
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable (by norm_num)
  exact subgrad_of_min hA1.g_properClosedConvex (hφd (x (k + 1))).hasGradientAt (hrun.isMin k)

lemma step_real (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) (k : ℕ)
    (a b : ℝ) (ha : g (x k) = (a : ℝ)) (hb : g (x (k + 1)) = (b : ℝ)) :
    f (x (k + 1)) + b - h (x (k + 1)) + L * bregman φ (x k) (x (k + 1)) ≤
      f (x k) + a - h (x k) + δ * L * bregman φ (prev x k) (x k) := by
  have hsub := (opt_step hA1 hrun k).2 (x k)
  rw [ha, hb] at hsub
  have F1 : b + ⟪L • gradient φ (extrap x β k) - gradient f (extrap x β k) + ξ k
          - L • gradient φ (x (k + 1)), x k - x (k + 1)⟫_ℝ ≤ a := by exact_mod_cast hsub
  have hξ := (hrun.ξ_mem k).2 (x (k + 1))
  simp only at hξ
  have F2 : h (x k) + ⟪ξ k, x (k + 1) - x k⟫_ℝ ≤ h (x (k + 1)) := by exact_mod_cast hξ
  have F3 := f_up hA1 (x (k + 1)) (extrap x β k)
  have F4 := f_low hA1 (x k) (extrap x β k)
  unfold bregman at F3 F4
  have := step_alg (x k) (x (k + 1)) (extrap x β k) (ξ k) (gradient φ (extrap x β k))
    (gradient f (extrap x β k)) (gradient φ (x (k + 1))) (f (x k)) (f (x (k + 1)))
    (f (extrap x β k)) (h (x k)) (h (x (k + 1))) a b (φ (x k)) (φ (x (k + 1))) (φ (extrap x β k))
    L l F1 F2 F3 F4
  have hc := hrun.extrap_cond k
  unfold bregman at this hc ⊢
  linarith

end main

section core
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}

lemma norm_tendsto_of_sq {v : ℕ → E} {D : ℕ → ℝ} {C : ℝ} (hD : Tendsto D atTop (𝓝 0))
    (hle : ∀ n, ‖v n‖ ^ 2 ≤ C * D n) : Tendsto (fun n => ‖v n‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.sqrt (C * D n)) atTop (𝓝 0) := by
    have hCD : Tendsto (fun n => C * D n) atTop (𝓝 0) := by simpa using hD.const_mul C
    have := (Real.continuous_sqrt.tendsto 0).comp hCD
    rw [Real.sqrt_zero] at this
    exact this
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h1
  calc ‖v n‖ = Real.sqrt (‖v n‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * D n) := Real.sqrt_le_sqrt (hle n)

lemma core (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ) :
    Tendsto (fun n => bregman φ (prev x n) (x n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖x n - prev x n‖) atTop (𝓝 0) ∧
    Tendsto (fun n => ‖x n - extrap x β n‖) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, hs⟩ := hA1.φ_strongConvex
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable (by norm_num)
  have hL := hA1.L_pos
  have hl := hA1.l_nonneg
  have hδ0 := hrun.δ_pos
  have hδ1 := hrun.δ_lt_one
  have hDsq : ∀ u y, ρ / 2 * ‖u - y‖ ^ 2 ≤ bregman φ u y := fun u y => breg_strong hφd hs u y
  have hD0 : ∀ u y, 0 ≤ bregman φ u y := fun u y =>
    le_trans (by positivity) (hDsq u y)
  set D : ℕ → ℝ := fun n => bregman φ (prev x n) (x n) with hDdef
  -- finiteness
  have hfin : ∀ n, g (x (n + 1)) ≠ ⊤ := fun n => (opt_step hA1 hrun n).1
  set gr : ℕ → ℝ := fun n => (g (x n)).toReal with hgrdef
  have hgr : ∀ n, g (x (n + 1)) = ((gr (n + 1) : ℝ) : EReal) := fun n =>
    (EReal.coe_toReal (hfin n) (hA1.g_properClosedConvex.1 _)).symm
  obtain ⟨α, hα⟩ := hA1.F_bddBelow
  set Q : ℕ → ℝ := fun j => f (x (j + 1)) + gr (j + 1) - h (x (j + 1)) + (1 + δ) * L / 2 * D (j + 1)
    with hQdef
  have hQlow : ∀ j, α ≤ Q j := by
    intro j
    have h1 := hα (x (j + 1))
    unfold objF at h1
    rw [hgr j] at h1
    have h2 : α ≤ f (x (j + 1)) + gr (j + 1) - h (x (j + 1)) := by exact_mod_cast h1
    have h3 : 0 ≤ (1 + δ) * L / 2 * D (j + 1) := by
      have := hD0 (prev x (j + 1)) (x (j + 1))
      positivity
    simp only [hQdef]; linarith
  have hstep : ∀ j, Q (j + 1) + (1 - δ) * L / 2 * (D (j + 2) + D (j + 1)) ≤ Q j := by
    intro j
    have h1 := step_real hA1 hrun (j + 1) (gr (j + 1)) (gr (j + 1 + 1)) (hgr j) (hgr (j + 1))
    have e1 : D (j + 2) = bregman φ (x (j + 1)) (x (j + 1 + 1)) := rfl
    have e2 : D (j + 1) = bregman φ (prev x (j + 1)) (x (j + 1)) := rfl
    simp only [hQdef]
    rw [e1]
    rw [e2] at *
    nlinarith [h1]
  have hanti : Antitone Q := antitone_nat_of_succ_le (fun j => by
    have := hstep j
    have h2 := hD0 (prev x (j + 2)) (x (j + 2))
    have h3 := hD0 (prev x (j + 1)) (x (j + 1))
    have : 0 ≤ (1 - δ) * L / 2 * (D (j + 2) + D (j + 1)) := by
      have : 0 ≤ D (j + 2) := h2
      have : 0 ≤ D (j + 1) := h3
      have : 0 < 1 - δ := by linarith
      positivity
    linarith)
  have hQconv : Tendsto Q atTop (𝓝 (⨅ j, Q j)) :=
    tendsto_atTop_ciInf hanti ⟨α, by rintro _ ⟨j, rfl⟩; exact hQlow j⟩
  have hQd : Tendsto (fun j => Q j - Q (j + 1)) atTop (𝓝 0) := by
    have := hQconv.sub (hQconv.comp (tendsto_add_atTop_nat 1))
    simpa using this
  have hκ : 0 < (1 - δ) * L / 2 := by
    have : 0 < 1 - δ := by linarith
    positivity
  have hDt : Tendsto (fun j => D (j + 1)) atTop (𝓝 0) := by
    have hr : Tendsto (fun j => ((1 - δ) * L / 2)⁻¹ * (Q j - Q (j + 1))) atTop (𝓝 0) := by
      simpa using hQd.const_mul (((1 - δ) * L / 2)⁻¹)
    refine squeeze_zero (fun j => hD0 _ _) (fun j => ?_) hr
    have h1 := hstep j
    have h2 : 0 ≤ D (j + 2) := hD0 _ _
    rw [← mul_le_mul_iff_of_pos_left hκ, ← mul_assoc, mul_inv_cancel₀ hκ.ne', one_mul]
    nlinarith
  have hD : Tendsto D atTop (𝓝 0) := (tendsto_add_atTop_iff_nat 1).1 hDt
  refine ⟨hD, ?_, ?_⟩
  · refine norm_tendsto_of_sq (C := 2 / ρ) hD (fun n => ?_)
    have h1 := hDsq (prev x n) (x n)
    rw [norm_sub_rev] at h1
    have e : 2 / ρ * D n = 2 / ρ * bregman φ (prev x n) (x n) := rfl
    rw [e]
    rw [show ‖x n - prev x n‖ ^ 2 = 2 / ρ * (ρ / 2 * ‖x n - prev x n‖ ^ 2) by field_simp]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · refine norm_tendsto_of_sq (C := 2 * δ * L / (ρ * (L + l))) hD (fun n => ?_)
    have h1 := hDsq (x n) (extrap x β n)
    have h2 := hrun.extrap_cond n
    have hLl : 0 < L + l := by linarith
    have h3 : (L + l) * (ρ / 2 * ‖x n - extrap x β n‖ ^ 2) ≤ δ * L * D n :=
      le_trans (mul_le_mul_of_nonneg_left h1 hLl.le) h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [h3]
end core

lemma ereal_add_tendsto {ι : Type*} {l : Filter ι} {u v : ι → EReal} {a b : EReal}
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) (h : a ≠ ⊤ ∨ b ≠ ⊥) (h' : a ≠ ⊥ ∨ b ≠ ⊤) :
    Tendsto (fun i => u i + v i) l (𝓝 (a + b)) :=
  (EReal.continuousAt_add (p := (a, b)) h h').tendsto.comp (hu.prodMk_nhds hv)

lemma objF_eq {E : Type*} (f : E → ℝ) (g : E → EReal) (h : E → ℝ) (u : E) :
    objF f g h u = (((f u : ℝ) : EReal) + g u) + ((-h u : ℝ) : EReal) := by
  unfold objF; rw [sub_eq_add_neg, EReal.coe_neg]

lemma grad_cont {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  have : gradient f = fun x => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := rfl
  rw [this]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

lemma subdiff_bdd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {h : E → ℝ} (hh : ConvexOn ℝ Set.univ h) (x0 : E) :
    ∃ M : ℝ, ∀ w : E, ‖w - x0‖ ≤ 1 → ∀ v ∈ convexSubdiff (fun y => ((h y : ℝ) : EReal)) w,
      ‖v‖ ≤ M := by
  have hcont : Continuous h := by
    have := hh.continuousOn isOpen_univ
    exact continuousOn_univ.1 this
  obtain ⟨C, hC⟩ := (isCompact_closedBall x0 2).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨2 * C, fun w hw v hv => ?_⟩
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC x0 (by simp))
  by_cases hv0 : v = 0
  · rw [hv0]; simp; linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  set u := w + ‖v‖⁻¹ • v with hu
  have hu1 : ‖u - x0‖ ≤ 2 := by
    have : u - x0 = (w - x0) + ‖v‖⁻¹ • v := by rw [hu]; abel
    rw [this]
    calc ‖(w - x0) + ‖v‖⁻¹ • v‖ ≤ ‖w - x0‖ + ‖‖v‖⁻¹ • v‖ := norm_add_le _ _
      _ ≤ 1 + 1 := by
        gcongr
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvpos.ne']
      _ = 2 := by norm_num
  have hw2 : ‖w - x0‖ ≤ 2 := by linarith
  have h1 := hv.2 u
  simp only at h1
  have h2 : h w + ⟪v, u - w⟫_ℝ ≤ h u := by exact_mod_cast h1
  have h3 : ⟪v, u - w⟫_ℝ = ‖v‖ := by
    rw [hu, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hb1 := hC u (by simpa [dist_eq_norm] using hu1)
  have hb2 := hC w (by simpa [dist_eq_norm] using hw2)
  have := (abs_le.1 (by simpa using hb1 : |h u| ≤ C)).2
  have := (abs_le.1 (by simpa using hb2 : |h w| ≤ C)).1
  linarith

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {g : E → EReal} {h : E → ℝ} {φ : E → ℝ} {L l δ : ℝ}
    {x : ℕ → E} {β : ℕ → ℝ} {ξ : ℕ → E}
    (hA1 : Assumption1 f g h φ L l) (hrun : IsDCAeRun f g h φ L l δ x β ξ)
    (kj : ℕ → ℕ) (hkj : StrictMono kj) (xstar : E)
    (hconv : Tendsto (fun j => x (kj j)) atTop (𝓝 xstar)) :
    Tendsto (fun j => lyapunov f g h φ L δ (zseq x (kj j))) atTop
      (𝓝 (lyapunov f g h φ L δ (WithLp.toLp 2 (xstar, xstar)))) := by
  obtain ⟨hD, hdx, hdy⟩ := core hA1 hrun
  have hL := hA1.L_pos
  have hφd : Differentiable ℝ φ := hA1.φ_contDiff.differentiable (by norm_num)
  set m : ℕ → ℕ := fun j => kj (j + 1) with hmdef
  have hmge : ∀ j, j + 1 ≤ m j := fun j => hkj.id_le (j + 1)
  have hmtop : Tendsto m atTop atTop := hkj.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  set q : ℕ → ℕ := fun j => m j - 1 with hqdef
  have hq : ∀ j, q j + 1 = m j := fun j => by have := hmge j; simp only [hqdef]; omega
  have hqtop : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun j => by have := hmge j; show j ≤ m j - 1; omega) tendsto_id
  have hxm : Tendsto (fun j => x (m j)) atTop (𝓝 xstar) := hconv.comp (tendsto_add_atTop_nat 1)
  have hxm' : Tendsto (fun j => ‖x (m j) - xstar‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hxm
  have hd1 : Tendsto (fun j => x (m j) - x (q j)) atTop (𝓝 0) := by
    have := hdx.comp hmtop
    refine (tendsto_zero_iff_norm_tendsto_zero).2 ?_
    refine this.congr (fun j => ?_)
    simp only [Function.comp]
    rw [← hq j]; rfl
  have hxq : Tendsto (fun j => x (q j)) atTop (𝓝 xstar) := by
    have := hxm.sub hd1
    simpa using this
  have hd2 : Tendsto (fun j => x (q j) - extrap x β (q j)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).2 (hdy.comp hqtop)
  have hyq : Tendsto (fun j => extrap x β (q j)) atTop (𝓝 xstar) := by
    have := hxq.sub hd2
    simpa using this
  obtain ⟨M, hM⟩ := subdiff_bdd hA1.h_convex xstar
  have hxqe : ∀ᶠ j in atTop, ‖x (q j) - xstar‖ ≤ 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.1 hxq).eventually (Iic_mem_nhds one_pos)
  have hgφc := grad_cont hA1.φ_contDiff
  have hgfc := grad_cont hA1.f_contDiff
  have hb1 : ∀ᶠ j in atTop, ‖gradient φ (extrap x β (q j))‖ ≤ ‖gradient φ xstar‖ + 1 :=
    ((hgφc.tendsto xstar).comp hyq).norm.eventually (Iic_mem_nhds (lt_add_one _))
  have hb2 : ∀ᶠ j in atTop, ‖gradient f (extrap x β (q j))‖ ≤ ‖gradient f xstar‖ + 1 :=
    ((hgfc.tendsto xstar).comp hyq).norm.eventually (Iic_mem_nhds (lt_add_one _))
  have hb3 : ∀ᶠ j in atTop, ‖gradient φ (x (m j))‖ ≤ ‖gradient φ xstar‖ + 1 :=
    ((hgφc.tendsto xstar).comp hxm).norm.eventually (Iic_mem_nhds (lt_add_one _))
  set U : ℕ → E := fun j => L • gradient φ (extrap x β (q j)) - gradient f (extrap x β (q j)) + ξ (q j)
      - L • gradient φ (x (m j)) with hUdef
  set B : ℝ := |L| * (‖gradient φ xstar‖ + 1) + (‖gradient f xstar‖ + 1) + M
      + |L| * (‖gradient φ xstar‖ + 1) with hBdef
  have hUb : ∀ᶠ j in atTop, ‖U j‖ ≤ B := by
    filter_upwards [hxqe, hb1, hb2, hb3] with j h1 h2 h3 h4
    have hξ := hM (x (q j)) (by simpa using h1) (ξ (q j)) (hrun.ξ_mem (q j))
    simp only [hUdef]
    calc ‖L • gradient φ (extrap x β (q j)) - gradient f (extrap x β (q j)) + ξ (q j)
            - L • gradient φ (x (m j))‖
        ≤ ‖L • gradient φ (extrap x β (q j))‖ + ‖gradient f (extrap x β (q j))‖ + ‖ξ (q j)‖
            + ‖L • gradient φ (x (m j))‖ := by
          refine (norm_sub_le _ _).trans ?_
          gcongr
          exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ B := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs]
          simp only [hBdef]
          gcongr
  have hE : Tendsto (fun j => ⟪U j, xstar - x (m j)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hxm'.const_mul B)
    filter_upwards [hUb] with j hj
    calc ‖⟪U j, xstar - x (m j)⟫_ℝ‖ ≤ ‖U j‖ * ‖xstar - x (m j)‖ := norm_inner_le_norm _ _
      _ ≤ B * ‖x (m j) - xstar‖ := by
          rw [norm_sub_rev xstar (x (m j))]; exact mul_le_mul_of_nonneg_right hj (norm_nonneg (x (m j) - xstar))
  have hlsc := hA1.g_properClosedConvex.2.2.1
  have hgT : Tendsto (fun j => g (x (m j))) atTop (𝓝 (g xstar)) := by
    by_cases hgx : g xstar = ⊤
    · rw [hgx]
      refine EReal.tendsto_nhds_top_iff_real.2 (fun r => ?_)
      have hr' : (r : EReal) < g xstar := by rw [hgx]; exact EReal.coe_lt_top r
      exact hxm.eventually (hlsc xstar (r : EReal) hr')
    · obtain ⟨a, ha⟩ : ∃ a : ℝ, g xstar = (a : ℝ) :=
        ⟨(g xstar).toReal, (EReal.coe_toReal hgx (hA1.g_properClosedConvex.1 _)).symm⟩
      rw [ha]
      refine tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
      · have hr' : r < g xstar := by rw [ha]; exact hr
        exact hxm.eventually (hlsc xstar r hr')
      · obtain ⟨r', hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hr
        have hr1' : a < r' := by exact_mod_cast hr1
        have hE' : Tendsto (fun j => -⟪U j, xstar - x (m j)⟫_ℝ) atTop (𝓝 0) := by
          simpa using hE.neg
        have ev := hE'.eventually (gt_mem_nhds (sub_pos.2 hr1'))
        filter_upwards [ev] with j hj
        have hopt := (opt_step hA1 hrun (q j)).2 xstar
        rw [hq j, ha] at hopt
        have hne := (opt_step hA1 hrun (q j)).1
        rw [hq j] at hne
        obtain ⟨b, hb⟩ : ∃ b : ℝ, g (x (m j)) = (b : ℝ) :=
          ⟨(g (x (m j))).toReal, (EReal.coe_toReal hne (hA1.g_properClosedConvex.1 _)).symm⟩
        have hopt' : g (x (m j)) + ((⟪U j, xstar - x (m j)⟫_ℝ : ℝ) : EReal) ≤ (a : EReal) := hopt
        rw [hb] at hopt' ⊢
        have : b + ⟪U j, xstar - x (m j)⟫_ℝ ≤ a := by exact_mod_cast hopt'
        have : b < r' := by linarith
        exact lt_trans (by exact_mod_cast this) hr2
  have hhc : Continuous h := continuousOn_univ.1 (hA1.h_convex.continuousOn isOpen_univ)
  have hF : Tendsto (fun j => objF f g h (x (m j))) atTop (𝓝 (objF f g h xstar)) := by
    simp only [objF_eq]
    have t1 : Tendsto (fun j => ((f (x (m j)) : ℝ) : EReal)) atTop (𝓝 ((f xstar : ℝ) : EReal)) :=
      EReal.tendsto_coe.2 ((hA1.f_contDiff.continuous.tendsto xstar).comp hxm)
    have t2 : Tendsto (fun j => ((-h (x (m j)) : ℝ) : EReal)) atTop (𝓝 ((-h xstar : ℝ) : EReal)) :=
      EReal.tendsto_coe.2 (((hhc.neg).tendsto xstar).comp hxm)
    exact ereal_add_tendsto (ereal_add_tendsto t1 hgT (Or.inl (EReal.coe_ne_top _))
      (Or.inl (EReal.coe_ne_bot _))) t2 (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hDm : Tendsto (fun j => (((1 + δ) * L / 2 * bregman φ (prev x (m j)) (x (m j)) : ℝ) : EReal))
      atTop (𝓝 ((0 : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have := (hD.comp hmtop).const_mul ((1 + δ) * L / 2)
    simpa using this
  have hbz : bregman φ xstar xstar = 0 := by simp [bregman]
  rw [← tendsto_add_atTop_iff_nat 1]
  have key := ereal_add_tendsto hF hDm (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have e1 : lyapunov f g h φ L δ (WithLp.toLp 2 (xstar, xstar)) = objF f g h xstar + ((0 : ℝ) : EReal) := by
    unfold lyapunov
    simp [hbz]
  rw [e1]
  refine key.congr (fun j => ?_)
  unfold lyapunov zseq
  rfl
