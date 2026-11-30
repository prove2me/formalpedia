-- Prove2me | Definitions.hex_05.hex_6d.Def_EthierKurtz_gp_support_A
-- name    : EthierKurtz_gp_support_A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:18:16.468039+00:00
-- url     : https://prove2.me/theorems/056d52c2-c7cc-44db-be74-9d9e4809c03d
-- title:
--   Gaussian potentials I: Gaussian averages, the resolvent and its backward equation
-- statement:
--   Support library (part 1 of 4) for the Gaussian potential estimates of Stroock–Varadhan, Chapter 7, §7.1.
--
--   Let $a_0:\mathbb R\to\mathbb R^{d\times d}$ be measurable, symmetric, with $c|\theta|^2\le\langle\theta,a_0(t)\theta\rangle$ and $\|a_0(t)\|\le M$, and put $A(t,s)=\int_t^s a_0(r)\,dr$. This module introduces:
--
--   1. the centred Gaussian measure $\gamma_B$ with covariance $B\succeq0$ and the Gaussian average $P_B\psi(x)=\int\psi(x+w)\,\gamma_B(dw)$, with its semigroup law $P_{B_1+B_2}=P_{B_1}P_{B_2}$, Lipschitz, continuity and differentiation properties;
--   2. the Gaussian potential (resolvent)
--   $$U_\lambda H(t,x)=\int_0^\infty e^{-\lambda\tau}\,P_{A(t,t+\tau)}H(t+\tau,\cdot)(x)\,d\tau ,$$
--   its joint continuity, smoothness in $x$ with $D_xU_\lambda H=U_\lambda(D_xH)$ for $H\in C_c^\infty$;
--   3. the integrated backward equation $u(t,x)-u(s,x)=\int_s^t(\lambda u-L_0(r)u-h)(r,x)\,dr$ for $u=U_\lambda h$.
--
--   The module is a sorry-free collection of definitions and supporting lemmas, imported by the solution of `EthierKurtz.gaussian_potential_estimates`.
-- source:
--   Stroock–Varadhan, Multidimensional Diffusion Processes (Springer 1979), Chapter 7, §7.1 (the operator G_λ for coefficients a(t) independent of x and its L^p estimates; Calderón–Zygmund estimates of the Appendix); Krylov, Lectures on Elliptic and Parabolic Equations in Sobolev Spaces (AMS GSM 96, 2008), Ch. 4.

import Mathlib
import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator
section
open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder
namespace EthierKurtz.AN
variable {d : ℕ}
def IsPSD (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) ∧ ∀ u, 0 ≤ ⟪u, B u⟫
noncomputable def mat (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ := (toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm B
noncomputable def sq (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (CFC.sqrt (mat B))
noncomputable def gm (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  multivariateGaussian 0 (mat B)
lemma inner_mat (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (x y : EuclideanSpace ℝ (Fin d)) : x ⬝ᵥ (mat B) *ᵥ y = ⟪x, B y⟫ := by
  rw [← inner_toEuclideanCLM]; simp [mat]
lemma mat_posSemidef {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hB : IsPSD B) : (mat B).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    have h1 := inner_mat B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    have h2 := inner_mat B (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    simp only [conjTranspose_apply, star_trivial]
    have := hB.1 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    rw [real_inner_comm] at this
    simp [dotProduct, mulVec] at h1 h2
    rw [h1, h2]; linarith
  · intro x
    have := inner_mat B (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    simp only [star_trivial]
    simpa using this ▸ hB.2 (WithLp.toLp 2 x)
instance (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (gm B) := by
  unfold gm multivariateGaussian; exact Measure.isProbabilityMeasure_map (by fun_prop)
lemma gm_eq_map (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    gm B = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (sq B) := by
  simp [gm, multivariateGaussian, sq]
lemma sq_selfAdjoint (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) : ⟪sq B u, v⟫ = ⟪u, sq B v⟫ := by
  have h : IsSelfAdjoint (sq B) := ((CFC.sqrt_nonneg (mat B)).isSelfAdjoint).map _
  rw [← ContinuousLinearMap.adjoint_inner_right, h.adjoint_eq]
lemma sq_sq {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hB : IsPSD B)
    (u : EuclideanSpace ℝ (Fin d)) : sq B (sq B u) = B u := by
  have h := CFC.sqrt_mul_sqrt_self (mat B) (mat_posSemidef hB).nonneg
  have : sq B * sq B = B := by
    rw [sq, ← map_mul, h]; simp [mat]
  rw [← ContinuousLinearMap.mul_apply, this]
lemma norm_sq_apply_sq {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hB : IsPSD B) (u : EuclideanSpace ℝ (Fin d)) : ‖sq B u‖ ^ 2 = ⟪u, B u⟫ := by
  rw [← real_inner_self_eq_norm_sq, sq_selfAdjoint, sq_sq hB]
lemma inner_le_norm_mul {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (u : EuclideanSpace ℝ (Fin d)) : ⟪u, B u⟫ ≤ ‖B‖ * ‖u‖ ^ 2 := by
  calc ⟪u, B u⟫ ≤ ‖u‖ * ‖B u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖B‖ * ‖u‖) := by gcongr; exact B.le_opNorm u
    _ = ‖B‖ * ‖u‖ ^ 2 := by ring
lemma norm_sq_apply_le {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hB : IsPSD B) (u : EuclideanSpace ℝ (Fin d)) : ‖sq B u‖ ≤ Real.sqrt ‖B‖ * ‖u‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (sq B u)), norm_sq_apply_sq hB,
    ← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_mul (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (inner_le_norm_mul u)
lemma charFun_gm {B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hB : IsPSD B)
    (ξ : EuclideanSpace ℝ (Fin d)) : charFun (gm B) ξ = Complex.exp (-(⟪ξ, B ξ⟫ / 2 : ℝ)) := by
  rw [gm, charFun_multivariateGaussian (mat_posSemidef hB), inner_mat]
  congr 1; simp
lemma gm_add {B₁ B₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (h₁ : IsPSD B₁) (h₂ : IsPSD B₂) : gm (B₁ + B₂) = gm B₁ ∗ gm B₂ := by
  have h₃ : IsPSD (B₁ + B₂) := ⟨fun u v => by simp [inner_add_left, inner_add_right, h₁.1, h₂.1],
    fun u => by simpa [inner_add_right] using add_nonneg (h₁.2 u) (h₂.2 u)⟩
  apply Measure.ext_of_charFun
  funext ξ
  rw [charFun_conv, charFun_gm h₃, charFun_gm h₁, charFun_gm h₂, ← Complex.exp_add]
  congr 1; push_cast; simp [inner_add_right]; ring
end EthierKurtz.AN
end
section
open MeasureTheory
open scoped ContDiff
namespace EthierKurtz.AN
set_option synthInstance.maxHeartbeats 200000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
lemma mv_ball {f : V → W} {C r : ℝ} (hf : Differentiable ℝ f)
    (h : ∀ v, ‖v‖ ≤ r → ‖fderiv ℝ f v‖ ≤ C) (w : V) (hw : ‖w‖ ≤ r) :
    ‖f w - f 0‖ ≤ C * ‖w‖ := by
  have := (convex_closedBall (0 : V) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf x) (fun x hx => h x (by simpa using hx)) (Metric.mem_closedBall_self
      ((norm_nonneg w).trans hw)) (by simpa using hw)
  simpa using this
lemma taylor2 {ψ : V → ℝ} (hψ : ContDiff ℝ 2 ψ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y z, ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) z‖ ≤ K * ‖y - z‖) (x w : V) :
    |ψ (x + w) - ψ x - fderiv ℝ ψ x w - (1 / 2) * fderiv ℝ (fderiv ℝ ψ) x w w| ≤
      K * ‖w‖ ^ 3 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have d0 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have d1 : Differentiable ℝ (fderiv ℝ ψ) := h1.differentiable (by norm_num)
  set B := fderiv ℝ (fderiv ℝ ψ) x
  set r := ‖w‖
  have hsymm : ∀ u v, B u v = B v u := fun u v =>
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) u v
  have hD2 : ∀ v : V, ‖fderiv ℝ (fderiv ℝ ψ) (x + v) - B‖ ≤ K * ‖v‖ := by
    intro v
    simpa [B] using hK (x + v) x
  set G : V → V →L[ℝ] ℝ := fun v => fderiv ℝ ψ (x + v) - B v
  have dG : Differentiable ℝ G := (d1.comp (differentiable_const _ |>.add differentiable_id)).sub
    B.differentiable
  have fG : ∀ v, fderiv ℝ G v = fderiv ℝ (fderiv ℝ ψ) (x + v) - B := by
    intro v
    have e1 : HasFDerivAt (fun v => fderiv ℝ ψ (x + v)) (fderiv ℝ (fderiv ℝ ψ) (x + v)) v := by
      have := (d1 (x + v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_add x)
      simp only [ContinuousLinearMap.comp_id] at this
      exact this
    exact (e1.sub B.hasFDerivAt).fderiv
  have hG : ‖G w - G 0‖ ≤ K * r * r := by
    have := mv_ball (f := G) (C := K * r) (r := r) dG (fun v hv => by
      rw [fG]; exact (hD2 v).trans (by gcongr)) w le_rfl
    exact this
  set R : V → ℝ := fun v => ψ (x + v) - ψ x - fderiv ℝ ψ x v - (1 / 2) * B v v
  have fR : ∀ v, HasFDerivAt R (G v - G 0) v := by
    intro v
    have e0 : HasFDerivAt (fun v => ψ (x + v)) (fderiv ℝ ψ (x + v)) v := by
      have := (d0 (x + v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_add x)
      simp only [ContinuousLinearMap.comp_id] at this
      exact this
    have e2 : HasFDerivAt (fun v => B v v) (B.precompR V v (ContinuousLinearMap.id ℝ V) +
        B.precompL V (ContinuousLinearMap.id ℝ V) v) v :=
      B.hasFDerivAt_of_bilinear (hasFDerivAt_id v) (hasFDerivAt_id v)
    have := ((e0.sub_const (ψ x)).sub (fderiv ℝ ψ x).hasFDerivAt).sub (e2.const_mul (1 / 2))
    refine this.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ?_
    simp [G, hsymm u v]
    ring
  have hR : ‖R w - R 0‖ ≤ K * r * r * ‖w‖ :=
    mv_ball (f := R) (C := K * r * r) (r := r) (fun v => (fR v).differentiableAt)
      (fun v hv => by
        rw [(fR v).fderiv]
        have := mv_ball (f := G) (C := K * r) (r := r) dG (fun u hu => by
          rw [fG]; exact (hD2 u).trans (by gcongr)) v hv
        calc ‖G v - G 0‖ ≤ K * r * ‖v‖ := this
          _ ≤ K * r * r := by gcongr) w le_rfl
  have : R 0 = 0 := by simp [R]
  rw [this, sub_zero] at hR
  simpa [R, r, Real.norm_eq_abs, pow_succ, mul_assoc] using hR
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
lemma integral_gm (B : E →L[ℝ] E) {F : E → ℝ} (hF : Measurable F) :
    ∫ w, F w ∂gm B = ∫ z, F (sq B z) ∂stdGaussian E := by
  rw [gm_eq_map, integral_map (by fun_prop) hF.aestronglyMeasurable]
lemma integrable_gm (B : E →L[ℝ] E) {F : E → ℝ} (hF : Measurable F) :
    Integrable F (gm B) ↔ Integrable (fun z => F (sq B z)) (stdGaussian E) := by
  rw [gm_eq_map, integrable_map_measure hF.aestronglyMeasurable (by fun_prop)]; rfl
noncomputable def mom (d k : ℕ) : ℝ := ∫ z, ‖z‖ ^ k ∂stdGaussian (EuclideanSpace ℝ (Fin d))
lemma integrable_norm_pow_std (k : ℕ) :
    Integrable (fun z : E => ‖z‖ ^ k) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow'
lemma mom_nonneg (k : ℕ) : 0 ≤ mom d k := integral_nonneg fun _ => by positivity
lemma integrable_norm_pow_gm (B : E →L[ℝ] E) (k : ℕ) :
    Integrable (fun w : E => ‖w‖ ^ k) (gm B) := by
  have : IsGaussian (gm B) := by unfold gm; infer_instance
  exact (IsGaussian.memLp_id (gm B) k (by simp)).integrable_norm_pow'
lemma moment_gm_le {B : E →L[ℝ] E} (hB : IsPSD B) (k : ℕ) :
    ∫ w, ‖w‖ ^ k ∂gm B ≤ Real.sqrt ‖B‖ ^ k * mom d k := by
  rw [integral_gm B (by fun_prop), mom, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((integrable_norm_pow_std k).const_mul _) (Filter.Eventually.of_forall fun z => ?_)
  show ‖sq B z‖ ^ k ≤ √‖B‖ ^ k * ‖z‖ ^ k
  rw [← mul_pow]; gcongr; exact norm_sq_apply_le hB z
lemma integral_inner_gm (B : E →L[ℝ] E) (v : E) : ∫ w, ⟪v, w⟫ ∂gm B = 0 := by
  have h1 : Integrable (fun w : E => w) (gm B) := by
    have : IsGaussian (gm B) := by unfold gm; infer_instance
    exact IsGaussian.integrable_id
  rw [integral_inner h1, show ∫ w, w ∂gm B = 0 by simp [gm]]; simp
lemma integral_inner_mul_inner_gm {B : E →L[ℝ] E} (hB : IsPSD B) (u v : E) :
    ∫ w, ⟪u, w⟫ * ⟪v, w⟫ ∂gm B = ⟪u, B v⟫ := by
  rw [integral_gm B (by fun_prop)]
  have h : covarianceBilin (stdGaussian E) = innerSL ℝ := covarianceBilin_stdGaussian
  have h2 := covarianceBilin_apply (μ := stdGaussian E) IsGaussian.memLp_two_id (sq B u) (sq B v)
  have hm : ∫ x, id x ∂stdGaussian E = 0 := integral_id_stdGaussian
  rw [h, hm] at h2
  simp only [sub_zero, innerSL_apply_apply] at h2
  simp_rw [← sq_selfAdjoint B]
  rw [← h2]
  show ⟪sq B u, sq B v⟫ = _
  rw [sq_selfAdjoint, sq_sq hB]
noncomputable def genF (C : E →L[ℝ] E) (F : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
    (C (EuclideanSpace.single j 1)) i * F (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
lemma bilin_expand (F : E →L[ℝ] E →L[ℝ] ℝ) (w : E) :
    F w w = ∑ i : Fin d, ∑ j : Fin d, (⟪EuclideanSpace.single i 1, w⟫ *
      ⟪EuclideanSpace.single j 1, w⟫) * F (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hw : w = ∑ i : Fin d, ⟪EuclideanSpace.single i 1, w⟫ • EuclideanSpace.single i 1 := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w]
    simp [EuclideanSpace.inner_single_left]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
lemma integral_bilin_gm {B : E →L[ℝ] E} (hB : IsPSD B) (F : E →L[ℝ] E →L[ℝ] ℝ) :
    ∫ w, F w w ∂gm B = 2 * genF B F := by
  simp_rw [bilin_expand F]
  have hint : ∀ i j : Fin d, Integrable (fun w : E => ⟪EuclideanSpace.single i 1, w⟫ *
      ⟪EuclideanSpace.single j 1, w⟫) (gm B) := by
    intro i j
    refine ((integrable_norm_pow_gm B 2).const_mul 1).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |⟪EuclideanSpace.single i (1:ℝ), w⟫| * |⟪EuclideanSpace.single j (1:ℝ), w⟫|
        ≤ ‖w‖ * ‖w‖ := by
          gcongr <;> (refine (abs_real_inner_le_norm _ _).trans ?_; simp)
      _ = 1 * ‖w‖ ^ 2 := by ring
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
    (hint i j).mul_const _)]
  simp_rw [integral_finsetSum _ (fun j _ => (hint _ j).mul_const _), integral_mul_const,
    integral_inner_mul_inner_gm hB, genF, EuclideanSpace.inner_single_left]
  simp [Finset.mul_sum]
noncomputable def Pg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] E)
    (ψ : E → F) (x : E) : F := ∫ w, ψ (x + w) ∂gm B
lemma Pg_taylor {C : E →L[ℝ] E} (hC : IsPSD C) {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {S : ℝ} (hS : ∀ y, |ψ y| ≤ S) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y z, ‖fderiv ℝ (fderiv ℝ ψ) y - fderiv ℝ (fderiv ℝ ψ) z‖ ≤ K * ‖y - z‖) (x : E) :
    |Pg C ψ x - ψ x - genF C (fderiv ℝ (fderiv ℝ ψ) x)| ≤
      K * (Real.sqrt ‖C‖ ^ 3 * mom d 3) := by
  have hc : Continuous ψ := hψ.continuous
  have i0 : Integrable (fun w => ψ (x + w)) (gm C) :=
    (integrable_const S).mono' (by fun_prop) (Filter.Eventually.of_forall fun w => by
      simpa [Real.norm_eq_abs] using hS (x + w))
  have i1 : Integrable (fun w => fderiv ℝ ψ x w) (gm C) := by
    refine ((integrable_norm_pow_gm C 1).const_mul ‖fderiv ℝ ψ x‖).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun w => ?_)
    simpa using (fderiv ℝ ψ x).le_opNorm w
  have i2 : Integrable (fun w => fderiv ℝ (fderiv ℝ ψ) x w w) (gm C) := by
    refine ((integrable_norm_pow_gm C 2).const_mul ‖fderiv ℝ (fderiv ℝ ψ) x‖).mono'
      (by fun_prop) (Filter.Eventually.of_forall fun w => ?_)
    calc ‖fderiv ℝ (fderiv ℝ ψ) x w w‖ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x w‖ * ‖w‖ :=
          (fderiv ℝ (fderiv ℝ ψ) x w).le_opNorm w
      _ ≤ ‖fderiv ℝ (fderiv ℝ ψ) x‖ * ‖w‖ * ‖w‖ := by
          gcongr; exact (fderiv ℝ (fderiv ℝ ψ) x).le_opNorm w
      _ = _ := by ring
  have i3 := (integrable_norm_pow_gm C 3).const_mul K
  have hlin : ∫ w, fderiv ℝ ψ x w ∂gm C = 0 := by
    rw [ContinuousLinearMap.integral_comp_comm]
    · have : IsGaussian (gm C) := by unfold gm; infer_instance
      simp [gm]
    · have : IsGaussian (gm C) := by unfold gm; infer_instance
      exact IsGaussian.integrable_id
  have key : Pg C ψ x - ψ x - genF C (fderiv ℝ (fderiv ℝ ψ) x) =
      ∫ w, (ψ (x + w) - ψ x - fderiv ℝ ψ x w -
        (1 / 2) * fderiv ℝ (fderiv ℝ ψ) x w w) ∂gm C := by
    have j1 : Integrable (fun w => ψ (x + w) - ψ x) (gm C) := i0.sub (integrable_const _)
    have j2 : Integrable (fun w => ψ (x + w) - ψ x - fderiv ℝ ψ x w) (gm C) := j1.sub i1
    have j3 : Integrable (fun w => (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) x w w) (gm C) :=
      i2.const_mul _
    rw [integral_sub j2 j3, integral_sub j1 i1, integral_sub i0 (integrable_const _),
      integral_const_mul, integral_bilin_gm hC, hlin, Pg]
    simp
  rw [key]
  calc |∫ w, (ψ (x + w) - ψ x - fderiv ℝ ψ x w - (1 / 2) * fderiv ℝ (fderiv ℝ ψ) x w w) ∂gm C|
      ≤ ∫ w, K * ‖w‖ ^ 3 ∂gm C := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le i3 (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs]; exact taylor2 hψ hK0 hK x w
    _ ≤ K * (Real.sqrt ‖C‖ ^ 3 * mom d 3) := by
        rw [integral_const_mul]; gcongr; exact moment_gm_le hC 3
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
lemma isPSD_add {B₁ B₂ : E →L[ℝ] E} (h₁ : IsPSD B₁) (h₂ : IsPSD B₂) : IsPSD (B₁ + B₂) :=
  ⟨fun u v => by simp [inner_add_left, inner_add_right, h₁.1, h₂.1],
    fun u => by simpa [inner_add_right] using add_nonneg (h₁.2 u) (h₂.2 u)⟩
lemma isPSD_zero : IsPSD (0 : E →L[ℝ] E) := ⟨fun u v => by simp, fun u => by simp⟩
lemma isPSD_smul_one {v : ℝ} (hv : 0 ≤ v) : IsPSD (v • (1 : E →L[ℝ] E)) :=
  ⟨fun u w => by simp [inner_smul_left, inner_smul_right],
    fun u => by simp [inner_smul_right]; positivity⟩
lemma gm_zero : gm (0 : E →L[ℝ] E) = Measure.dirac 0 := by
  rw [gm_eq_map]
  have : sq (0 : E →L[ℝ] E) = 0 := by simp [sq, mat]
  rw [this]
  have : ((0 : E →L[ℝ] E) : E → E) = fun _ => 0 := rfl
  rw [this, Measure.map_const]; simp
lemma Pg_zero (ψ : E → F) (x : E) : Pg 0 ψ x = ψ x := by
  simp [Pg, gm_zero]
lemma integrable_Pg {ψ : E → F} (hψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S)
    (B : E →L[ℝ] E) (x : E) : Integrable (fun w => ψ (x + w)) (gm B) :=
  (integrable_const S).mono' (by fun_prop) (Filter.Eventually.of_forall fun w => hS _)
lemma Pg_norm_le {ψ : E → F} {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S) (B : E →L[ℝ] E) (x : E) :
    ‖Pg B ψ x‖ ≤ S := by
  have := norm_integral_le_of_norm_le_const (μ := gm B) (f := fun w => ψ (x + w))
    (C := S) (Filter.Eventually.of_forall fun w => hS _)
  simpa [Pg] using this
lemma Pg_sub {ψ₁ ψ₂ : E → F} (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) {S : ℝ}
    (hS₁ : ∀ y, ‖ψ₁ y‖ ≤ S) (hS₂ : ∀ y, ‖ψ₂ y‖ ≤ S) (B : E →L[ℝ] E) (x : E) :
    Pg B (fun y => ψ₁ y - ψ₂ y) x = Pg B ψ₁ x - Pg B ψ₂ x := by
  simp only [Pg]; exact integral_sub (integrable_Pg h₁ hS₁ B x) (integrable_Pg h₂ hS₂ B x)
lemma Pg_clm {ψ : E → F} (hψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S)
    (T : F →L[ℝ] G) (B : E →L[ℝ] E) (x : E) :
    T (Pg B ψ x) = Pg B (fun y => T (ψ y)) x := by
  simp only [Pg]; exact (T.integral_comp_comm (integrable_Pg hψ hS B x)).symm
lemma Pg_lip {ψ : E → F} (hψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S) {L : ℝ}
    (hL : ∀ y z, ‖ψ y - ψ z‖ ≤ L * ‖y - z‖) (B : E →L[ℝ] E) (x y : E) :
    ‖Pg B ψ x - Pg B ψ y‖ ≤ L * ‖x - y‖ := by
  simp only [Pg]
  rw [← integral_sub (integrable_Pg hψ hS B x) (integrable_Pg hψ hS B y)]
  have := norm_integral_le_of_norm_le_const (μ := gm B)
    (f := fun w => ψ (x + w) - ψ (y + w)) (C := L * ‖x - y‖)
    (Filter.Eventually.of_forall fun w => by simpa using hL (x + w) (y + w))
  simpa using this
lemma continuous_Pg {ψ : E → F} (hψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S)
    (B : E →L[ℝ] E) : Continuous (Pg B ψ) := by
  refine continuous_of_dominated (bound := fun _ => S) (fun x => (by fun_prop))
    (fun x => Filter.Eventually.of_forall fun w => hS _) (integrable_const S)
    (Filter.Eventually.of_forall fun w => by fun_prop)
lemma Pg_add {B₁ B₂ : E →L[ℝ] E} (h₁ : IsPSD B₁) (h₂ : IsPSD B₂) {ψ : E → F}
    (hψ : Continuous ψ) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S) (x : E) :
    Pg (B₁ + B₂) ψ x = Pg B₁ (Pg B₂ ψ) x := by
  simp only [Pg]
  rw [gm_add h₁ h₂, integral_conv]
  · simp [add_assoc]
  · exact (integrable_const S).mono' (μ := gm B₁ ∗ gm B₂) (f := fun w => ψ (x + w))
        (by fun_prop) (Filter.Eventually.of_forall fun w => hS _)
lemma Pg_sub_self {C : E →L[ℝ] E} (hC : IsPSD C) {ψ : E → F} (hψ : Continuous ψ) {S : ℝ}
    (hS : ∀ y, ‖ψ y‖ ≤ S) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ y z, ‖ψ y - ψ z‖ ≤ L * ‖y - z‖)
    (x : E) : ‖Pg C ψ x - ψ x‖ ≤ L * (Real.sqrt ‖C‖ * mom d 1) := by
  have e : Pg C ψ x - ψ x = ∫ w, (ψ (x + w) - ψ x) ∂gm C := by
    rw [integral_sub (integrable_Pg hψ hS C x) (integrable_const _)]; simp [Pg]
  rw [e]
  calc ‖∫ w, (ψ (x + w) - ψ x) ∂gm C‖ ≤ ∫ w, L * ‖w‖ ^ 1 ∂gm C := by
        refine norm_integral_le_of_norm_le ((integrable_norm_pow_gm C 1).const_mul L)
          (Filter.Eventually.of_forall fun w => ?_)
        simpa using hL (x + w) x
    _ ≤ L * (Real.sqrt ‖C‖ * mom d 1) := by
        rw [integral_const_mul]; gcongr; simpa using moment_gm_le hC 1
lemma Pg_incr {B C : E →L[ℝ] E} (hB : IsPSD B) (hC : IsPSD C) {ψ : E → F} (hψ : Continuous ψ)
    {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ y z, ‖ψ y - ψ z‖ ≤ L * ‖y - z‖) (x : E) :
    ‖Pg (B + C) ψ x - Pg B ψ x‖ ≤ L * (Real.sqrt ‖C‖ * mom d 1) := by
  rw [Pg_add hB hC hψ hS, ← Pg_sub (continuous_Pg hψ hS C) hψ (fun y => Pg_norm_le hS C y) hS]
  exact Pg_norm_le (fun y => Pg_sub_self hC hψ hS hL0 hL y) B x
lemma hasFDerivAt_Pg {ψ : E → F} (hψ : Differentiable ℝ ψ) (hψ' : Continuous (fderiv ℝ ψ))
    {S₁ : ℝ} (hS₁ : ∀ y, ‖fderiv ℝ ψ y‖ ≤ S₁) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S)
    (B : E →L[ℝ] E) (x : E) : HasFDerivAt (Pg B ψ) (Pg B (fderiv ℝ ψ) x) x := by
  have := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := gm B) (s := Set.univ)
    (F := fun x w => ψ (x + w)) (F' := fun x w => fderiv ℝ ψ (x + w)) (x₀ := x)
    (bound := fun _ => S₁) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (hψ.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (integrable_Pg hψ.continuous hS B x) ((hψ'.comp (by fun_prop)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun w x _ => hS₁ _) (integrable_const _)
    (Filter.Eventually.of_forall fun w x _ => by
      have := (hψ (x + w)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const w)
      simp only [ContinuousLinearMap.comp_id] at this
      exact this)
  exact this
lemma fderiv_Pg {ψ : E → F} (hψ : Differentiable ℝ ψ) (hψ' : Continuous (fderiv ℝ ψ))
    {S₁ : ℝ} (hS₁ : ∀ y, ‖fderiv ℝ ψ y‖ ≤ S₁) {S : ℝ} (hS : ∀ y, ‖ψ y‖ ≤ S)
    (B : E →L[ℝ] E) : fderiv ℝ (Pg B ψ) = Pg B (fderiv ℝ ψ) :=
  funext fun x => (hasFDerivAt_Pg hψ hψ' hS₁ hS B x).fderiv
end EthierKurtz.AN
end
section
open MeasureTheory Filter Topology
namespace EthierKurtz.AN
lemma tele {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f g : ℝ → F} {s t K : ℝ} (hst : s ≤ t) (hg : IntervalIntegrable g volume s t)
    (h : ∀ a b, s ≤ a → a ≤ b → b ≤ t →
      ‖f a - f b - ∫ q in a..b, g q‖ ≤ K * (b - a) * Real.sqrt (b - a)) :
    f s - f t = ∫ q in s..t, g q := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  have key : ∀ n : ℕ, 0 < n →
      ‖f s - f t - ∫ q in s..t, g q‖ ≤ K * (t - s) * Real.sqrt ((t - s) / n) := by
    intro n hn
    set hh := (t - s) / n with hhdef
    have hh0 : 0 ≤ hh := div_nonneg (sub_nonneg.2 hst) (by positivity)
    set p : ℕ → ℝ := fun k => s + k * hh
    have hp0 : p 0 = s := by simp [p]
    have hpn : p n = t := by
      simp only [p, hhdef]; field_simp; ring
    have hmono : ∀ k, k ≤ n → s ≤ p k ∧ p k ≤ t := by
      intro k hk
      have hk0 : 0 ≤ (k : ℝ) * hh := by positivity
      refine ⟨by simp only [p]; linarith, ?_⟩
      have : (k : ℝ) * hh ≤ n * hh := by gcongr
      have h2 : (n : ℝ) * hh = t - s := by simp only [hhdef]; field_simp
      simp only [p]; linarith
    have hstep : ∀ k, p (k + 1) - p k = hh := by intro k; simp [p]; ring
    have hint : ∀ k < n, IntervalIntegrable g volume (p k) (p (k + 1)) := by
      intro k hk
      exact hg.mono_set (Set.uIcc_subset_uIcc
        (Set.mem_uIcc.2 (Or.inl ⟨(hmono k hk.le).1, (hmono k hk.le).2⟩))
        (Set.mem_uIcc.2 (Or.inl ⟨(hmono (k+1) hk).1, (hmono (k+1) hk).2⟩)))
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) hint
    rw [hp0, hpn] at hsum
    have htel : f s - f t = ∑ k ∈ Finset.range n, (f (p k) - f (p (k + 1))) := by
      rw [Finset.sum_range_sub', hp0, hpn]
    rw [htel, ← hsum, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range n, (f (p k) - f (p (k + 1)) - ∫ q in p k..p (k + 1), g q)‖
        ≤ ∑ k ∈ Finset.range n, ‖f (p k) - f (p (k + 1)) - ∫ q in p k..p (k + 1), g q‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, K * hh * Real.sqrt hh := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' := Finset.mem_range.1 hk
          have := h (p k) (p (k + 1)) (hmono k hk'.le).1 (by linarith [hstep k])
            (hmono (k + 1) hk').2
          rwa [hstep k] at this
      _ = K * (t - s) * Real.sqrt ((t - s) / n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          simp only [hhdef]; field_simp
  have hK : Tendsto (fun n : ℕ => K * (t - s) * Real.sqrt ((t - s) / n)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => (t - s) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 := (Real.continuous_sqrt.tendsto 0).comp this
    simpa using h2.const_mul (K * (t - s))
  exact ge_of_tendsto hK (eventually_atTop.2 ⟨1, fun n hn => key n hn⟩)
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
def GoodCoef (c M : ℝ) (a₀ : ℝ → E →L[ℝ] E) : Prop :=
  Measurable a₀ ∧ (∀ t u v, ⟪a₀ t u, v⟫ = ⟪u, a₀ t v⟫) ∧
    (∀ t (θ : E), c * ‖θ‖ ^ 2 ≤ ⟪θ, a₀ t θ⟫) ∧ ∀ t, ‖a₀ t‖ ≤ M
noncomputable def Aint (a₀ : ℝ → E →L[ℝ] E) (t r : ℝ) : E →L[ℝ] E := ∫ q in t..r, a₀ q
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma GoodCoef.ii (ha : GoodCoef c M a₀) (t r : ℝ) : IntervalIntegrable a₀ volume t r := by
  refine (intervalIntegrable_const (c := M)).mono_fun ?_ ?_
  · exact ha.1.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun q => by simpa using (ha.2.2.2 q).trans (le_abs_self M)
lemma GoodCoef.ii_inner (ha : GoodCoef c M a₀) (u v : E) (t r : ℝ) :
    IntervalIntegrable (fun q => ⟪u, a₀ q v⟫) volume t r := by
  refine (intervalIntegrable_const (c := ‖u‖ * (M * ‖v‖))).mono_fun ?_ ?_
  · have h1 : Measurable fun q => a₀ q v :=
      (ContinuousLinearMap.apply ℝ E v).continuous.measurable.comp ha.1
    exact (measurable_const.inner h1).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun q => ?_
    have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖u‖ * (M * ‖v‖))]
    refine (abs_real_inner_le_norm _ _).trans ?_
    show _ ≤ ‖u‖ * (M * ‖v‖)
    gcongr
    exact ((a₀ q).le_opNorm v).trans (by gcongr; exact ha.2.2.2 q)
lemma inner_Aint (ha : GoodCoef c M a₀) (u v : E) (t r : ℝ) :
    ⟪u, Aint a₀ t r v⟫ = ∫ q in t..r, ⟪u, a₀ q v⟫ := by
  have := ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ E v)).intervalIntegral_comp_comm
    (ha.ii t r)
  simpa [Aint] using this.symm
lemma Aint_add (ha : GoodCoef c M a₀) (t s r : ℝ) :
    Aint a₀ t s + Aint a₀ s r = Aint a₀ t r :=
  intervalIntegral.integral_add_adjacent_intervals (ha.ii t s) (ha.ii s r)
@[simp] lemma Aint_self (t : ℝ) : Aint a₀ t t = 0 := by simp [Aint]
lemma Aint_norm (ha : GoodCoef c M a₀) {t r : ℝ} (htr : t ≤ r) : ‖Aint a₀ t r‖ ≤ M * (r - t) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := t) (b := r) (f := a₀)
    (C := M) (fun q _ => ha.2.2.2 q)
  simpa [Aint, abs_of_nonneg (sub_nonneg.2 htr), mul_comm] using this
lemma Aint_lower (ha : GoodCoef c M a₀) {t r : ℝ} (htr : t ≤ r) (θ : E) :
    c * (r - t) * ‖θ‖ ^ 2 ≤ ⟪θ, Aint a₀ t r θ⟫ := by
  rw [inner_Aint ha]
  have := intervalIntegral.integral_mono_on htr (intervalIntegrable_const (c := c * ‖θ‖ ^ 2))
    (ha.ii_inner θ θ t r) (fun q _ => ha.2.2.1 q θ)
  simpa [mul_comm, mul_assoc, mul_left_comm] using this
lemma Aint_psd (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {t r : ℝ} (htr : t ≤ r) :
    IsPSD (Aint a₀ t r) := by
  refine ⟨fun u v => ?_, fun u => ?_⟩
  · rw [real_inner_comm, inner_Aint ha, inner_Aint ha]
    congr 1; funext q; rw [real_inner_comm, ha.2.1]
  · exact le_trans (by have := sub_nonneg.2 htr; positivity) (Aint_lower ha htr u)
lemma Aint_sub_psd (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {t r v : ℝ} (htr : t ≤ r)
    (hv : v ≤ c * (r - t)) : IsPSD (Aint a₀ t r - v • (1 : E →L[ℝ] E)) := by
  refine ⟨fun u w => ?_, fun u => ?_⟩
  · simp [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      (Aint_psd ha hc htr).1, real_inner_comm]
  · simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have := Aint_lower ha htr u
    have : v * ‖u‖ ^ 2 ≤ c * (r - t) * ‖u‖ ^ 2 := by gcongr
    linarith
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def genFL (F : E →L[ℝ] E →L[ℝ] ℝ) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin d, ∑ j : Fin d,
    (F (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
      ((EuclideanSpace.proj i : E →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)))
lemma genFL_apply (F : E →L[ℝ] E →L[ℝ] ℝ) (C : E →L[ℝ] E) : genFL F C = genF C F := by
  simp [genFL, genF, ContinuousLinearMap.sum_apply, mul_comm]
noncomputable def genFR (C : E →L[ℝ] E) : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ i : Fin d, ∑ j : Fin d, ((C (EuclideanSpace.single j 1)) i) •
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1)))
lemma genFR_apply (C : E →L[ℝ] E) (F : E →L[ℝ] E →L[ℝ] ℝ) : genFR C F = genF C F := by
  simp [genFR, genF, ContinuousLinearMap.sum_apply]
lemma genF_sub (C : E →L[ℝ] E) (F F' : E →L[ℝ] E →L[ℝ] ℝ) :
    genF C F - genF C F' = genF C (F - F') := by
  rw [← genFR_apply, ← genFR_apply, ← genFR_apply]; exact ((genFR C).map_sub F F').symm
lemma genF_abs_le (C : E →L[ℝ] E) (F : E →L[ℝ] E →L[ℝ] ℝ) :
    |genF C F| ≤ (1 / 2) * (d : ℝ) ^ 2 * (‖C‖ * ‖F‖) := by
  unfold genF
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), mul_assoc]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i j : Fin d, |(C (EuclideanSpace.single j 1)) i *
      F (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ ‖C‖ * ‖F‖ := by
    intro i j
    rw [abs_mul]
    have h1 : |(C (EuclideanSpace.single j (1:ℝ))) i| ≤ ‖C‖ := by
      have := PiLp.norm_apply_le (C (EuclideanSpace.single j (1:ℝ))) i
      refine (le_of_eq_of_le (Real.norm_eq_abs _).symm this).trans ?_
      simpa using C.le_opNorm (EuclideanSpace.single j (1:ℝ))
    have h2 : |F (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j 1)| ≤ ‖F‖ := by
      rw [← Real.norm_eq_abs]
      simpa using F.le_opNorm₂ (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j 1)
    exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  calc ∑ i : Fin d, |∑ j : Fin d, (C (EuclideanSpace.single j 1)) i *
        F (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      ≤ ∑ i : Fin d, ∑ j : Fin d, ‖C‖ * ‖F‖ := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => this i j)
    _ = (d : ℝ) ^ 2 * (‖C‖ * ‖F‖) := by simp; ring
lemma continuous_genF : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] ℝ) => genF p.1 p.2 := by
  unfold genF
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  refine Continuous.mul ?_ ?_
  · exact ((EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp
      ((ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).continuous.comp continuous_fst))
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1)).continuous.comp
        continuous_snd))
lemma continuous_genF_right (C : E →L[ℝ] E) : Continuous fun F => genF C F := by
  have : (fun F => genF C F) = fun F => genFR C F := funext fun F => (genFR_apply C F).symm
  rw [this]; exact (genFR C).continuous
lemma ii_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) {f : ℝ → F} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) : IntervalIntegrable (fun q => L (f q)) volume a b :=
  ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩
lemma Pg_sub' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {ψ₁ ψ₂ : E → F}
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) {S₁ S₂ : ℝ}
    (hS₁ : ∀ y, ‖ψ₁ y‖ ≤ S₁) (hS₂ : ∀ y, ‖ψ₂ y‖ ≤ S₂) (B : E →L[ℝ] E) (x : E) :
    Pg B (fun y => ψ₁ y - ψ₂ y) x = Pg B ψ₁ x - Pg B ψ₂ x :=
  Pg_sub h₁ h₂ (fun y => (hS₁ y).trans (le_max_left S₁ S₂))
    (fun y => (hS₂ y).trans (le_max_right S₁ S₂)) B x
lemma contOn_of_sqrt {F : Type*} [NormedAddCommGroup F] {G : ℝ → F} {S : Set ℝ} {L : ℝ}
    (h : ∀ q ∈ S, ∀ q' ∈ S, ‖G q - G q'‖ ≤ L * Real.sqrt |q - q'|) : ContinuousOn G S := by
  intro q hq
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Filter.Tendsto (fun q' => L * Real.sqrt |q' - q|) (nhdsWithin q S) (nhds 0) := by
    have : Continuous (fun q' => L * Real.sqrt |q' - q|) := by fun_prop
    have := (this.tendsto q).mono_left (nhdsWithin_le_nhds (s := S))
    simpa using this
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with q' hq'
  exact h q' hq' q hq
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma genF_integral (ha : GoodCoef c M a₀) (F : E →L[ℝ] E →L[ℝ] ℝ) (a b : ℝ) :
    genF (Aint a₀ a b) F = ∫ q in a..b, genF (a₀ q) F := by
  simp_rw [← genFL_apply]
  exact ((genFL F).intervalIntegral_comp_comm (ha.ii a b)).symm
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma BK (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {S : ℝ}
    (hS : ∀ y, |φ y| ≤ S) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ y z, ‖fderiv ℝ (fderiv ℝ φ) y - fderiv ℝ (fderiv ℝ φ) z‖ ≤ K * ‖y - z‖)
    {S₂ : ℝ} (hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ S₂) (x : E) {s t r : ℝ}
    (hst : s ≤ t) (htr : t ≤ r) :
    Pg (Aint a₀ s r) φ x - Pg (Aint a₀ t r) φ x =
      ∫ q in s..t, genF (a₀ q) (Pg (Aint a₀ q r) (fderiv ℝ (fderiv ℝ φ)) x) := by
  set D2 := fderiv ℝ (fderiv ℝ φ) with hD2
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
  have hm1 : 0 ≤ mom d 1 := mom_nonneg 1
  have hm3 : 0 ≤ mom d 3 := mom_nonneg 3
  have hφc : Continuous φ := hφ.continuous
  have hφS : ∀ y, ‖φ y‖ ≤ S := fun y => by rw [Real.norm_eq_abs]; exact hS y
  have hD2c : Continuous D2 :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  set G : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun q => Pg (Aint a₀ q r) D2 x with hG
  have hGinc : ∀ q q', q ≤ q' → q' ≤ r →
      ‖G q - G q'‖ ≤ K * (Real.sqrt (M * (q' - q)) * mom d 1) := by
    intro q q' hqq hq'r
    have e : Aint a₀ q r = Aint a₀ q' r + Aint a₀ q q' := by rw [add_comm, Aint_add ha]
    simp only [G]; rw [e]
    refine (Pg_incr (Aint_psd ha hc hq'r) (Aint_psd ha hc hqq) hD2c hS₂ hK0 hK x).trans ?_
    gcongr
    exact Aint_norm ha hqq
  have hGc : ContinuousOn G (Set.Icc s t) := by
    refine contOn_of_sqrt (F := E →L[ℝ] E →L[ℝ] ℝ) (G := G) (L := K * mom d 1 * Real.sqrt M) fun q hq q' hq' => ?_
    rcases le_total q q' with h | h
    · calc _ ≤ _ := hGinc q q' h (hq'.2.trans htr)
        _ = _ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), Real.sqrt_mul hM]; ring
    · rw [norm_sub_rev (G q) (G q')]
      calc _ ≤ _ := hGinc q' q h (hq.2.trans htr)
        _ = _ := by rw [abs_of_nonneg (sub_nonneg.2 h), Real.sqrt_mul hM]; ring
  have hGb : ∀ q, ‖G q‖ ≤ S₂ := fun q => Pg_norm_le hS₂ _ x
  have hg : IntervalIntegrable (fun q => genF (a₀ q) (G q)) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    refine (integrable_const ((1 / 2) * (d : ℝ) ^ 2 * (M * S₂))).mono' ?_
      (Filter.Eventually.of_forall fun q => ?_)
    · exact continuous_genF.comp_aestronglyMeasurable₂ ha.1.aestronglyMeasurable
        (hGc.aestronglyMeasurable measurableSet_Icc)
    · rw [Real.norm_eq_abs]
      refine (genF_abs_le _ _).trans ?_
      gcongr
      · exact ha.2.2.2 q
      · exact hGb q
  refine tele (K := K * mom d 3 * (M * Real.sqrt M) +
      (1 / 2) * (d : ℝ) ^ 2 * M * (K * mom d 1 * Real.sqrt M))
    (f := fun q => Pg (Aint a₀ q r) φ x) hst hg fun a b hsa hab hbt => ?_
  have hbr : b ≤ r := hbt.trans htr
  have pab := Aint_psd ha hc hab
  have pbr := Aint_psd ha hc hbr
  have hnab : ‖Aint a₀ a b‖ ≤ M * (b - a) := Aint_norm ha hab
  have e1 : Aint a₀ a r = Aint a₀ b r + Aint a₀ a b := by rw [add_comm, Aint_add ha]
  set ψ₁ := Pg (Aint a₀ a b) φ
  have hψ₁c : Continuous ψ₁ := continuous_Pg hφc hφS _
  have hψ₁S : ∀ y, ‖ψ₁ y‖ ≤ S := fun y => Pg_norm_le hφS _ y
  set ψ₃ : E → ℝ := fun y => genF (Aint a₀ a b) (D2 y)
  have hψ₃c : Continuous ψ₃ := (continuous_genF_right (Aint a₀ a b)).comp hD2c
  have hψ₃S : ∀ y, ‖ψ₃ y‖ ≤ (1 / 2) * (d : ℝ) ^ 2 * (‖Aint a₀ a b‖ * S₂) := fun y => by
    rw [Real.norm_eq_abs]; refine (genF_abs_le _ _).trans ?_; gcongr; exact hS₂ y
  have hT : Pg (Aint a₀ b r) ψ₃ x = genF (Aint a₀ a b) (G b) := by
    simp only [ψ₃, G, ← genFR_apply]
    exact (Pg_clm (F := E →L[ℝ] E →L[ℝ] ℝ) (G := ℝ) hD2c hS₂ (genFR (Aint a₀ a b)) _ x).symm
  have hdiff : Pg (Aint a₀ a r) φ x - Pg (Aint a₀ b r) φ x - genF (Aint a₀ a b) (G b) =
      Pg (Aint a₀ b r) (fun y => ψ₁ y - φ y - ψ₃ y) x := by
    rw [e1, Pg_add pbr pab hφc hφS, ← hT, ← Pg_sub' hψ₁c hφc hψ₁S hφS,
      ← Pg_sub' (ψ₁ := fun y => ψ₁ y - φ y) (hψ₁c.sub hφc) hψ₃c
        (fun y => (norm_sub_le _ _).trans (add_le_add (hψ₁S y) (hφS y))) hψ₃S]
  have hR : ‖Pg (Aint a₀ b r) (fun y => ψ₁ y - φ y - ψ₃ y) x‖ ≤
      K * mom d 3 * (M * Real.sqrt M) * ((b - a) * Real.sqrt (b - a)) := by
    refine Pg_norm_le (fun y => ?_) _ x
    rw [Real.norm_eq_abs]
    refine (Pg_taylor pab hφ hS hK0 hK y).trans ?_
    have h3 : Real.sqrt ‖Aint a₀ a b‖ ^ 3 ≤ (M * Real.sqrt M) * ((b - a) * Real.sqrt (b - a)) := by
      have : Real.sqrt ‖Aint a₀ a b‖ ≤ Real.sqrt M * Real.sqrt (b - a) := by
        rw [← Real.sqrt_mul hM]; exact Real.sqrt_le_sqrt hnab
      calc Real.sqrt ‖Aint a₀ a b‖ ^ 3 ≤ (Real.sqrt M * Real.sqrt (b - a)) ^ 3 := by gcongr
        _ = (Real.sqrt M ^ 2 * Real.sqrt M) * (Real.sqrt (b - a) ^ 2 * Real.sqrt (b - a)) := by ring
        _ = _ := by rw [Real.sq_sqrt hM, Real.sq_sqrt (sub_nonneg.2 hab)]
    calc K * (Real.sqrt ‖Aint a₀ a b‖ ^ 3 * mom d 3)
        ≤ K * (((M * Real.sqrt M) * ((b - a) * Real.sqrt (b - a))) * mom d 3) := by gcongr
      _ = _ := by ring
  have hgab : IntervalIntegrable (fun q => genF (a₀ q) (G q)) volume a b :=
    hg.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hsa, hab.trans hbt⟩))
      (Set.mem_uIcc.2 (Or.inl ⟨hsa.trans hab, hbt⟩)))
  have hcab : IntervalIntegrable (fun q => genF (a₀ q) (G b)) volume a b := by
    simp_rw [← genFL_apply]; exact ii_clm _ (ha.ii a b)
  have hI : genF (Aint a₀ a b) (G b) - ∫ q in a..b, genF (a₀ q) (G q) =
      ∫ q in a..b, genF (a₀ q) (G b - G q) := by
    rw [genF_integral ha, ← intervalIntegral.integral_sub hcab hgab]
    congr 1; funext q; exact genF_sub _ _ _
  have hIb : ‖∫ q in a..b, genF (a₀ q) (G b - G q)‖ ≤
      (1 / 2) * (d : ℝ) ^ 2 * M * (K * mom d 1 * Real.sqrt M) * ((b - a) * Real.sqrt (b - a)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun q => genF (a₀ q) (G b - G q))
      (C := (1 / 2) * (d : ℝ) ^ 2 * M * (K * mom d 1 * Real.sqrt M) * Real.sqrt (b - a))
      (fun q hq => by
        rw [Set.uIoc_of_le hab] at hq
        rw [Real.norm_eq_abs]
        refine (genF_abs_le _ _).trans ?_
        have h1 : ‖G b - G q‖ ≤ K * mom d 1 * Real.sqrt M * Real.sqrt (b - a) := by
          rw [norm_sub_rev (G b) (G q)]
          refine (hGinc q b hq.2 hbr).trans ?_
          rw [Real.sqrt_mul hM]
          have : Real.sqrt (b - q) ≤ Real.sqrt (b - a) := Real.sqrt_le_sqrt (by linarith [hq.1])
          calc K * (Real.sqrt M * Real.sqrt (b - q) * mom d 1)
              ≤ K * (Real.sqrt M * Real.sqrt (b - a) * mom d 1) := by gcongr
            _ = _ := by ring
        calc (1 / 2) * (d : ℝ) ^ 2 * (‖a₀ q‖ * ‖G b - G q‖)
            ≤ (1 / 2) * (d : ℝ) ^ 2 * (M * (K * mom d 1 * Real.sqrt M * Real.sqrt (b - a))) := by
              gcongr; exact ha.2.2.2 q
          _ = _ := by ring)
    rw [abs_of_nonneg (sub_nonneg.2 hab)] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  calc ‖Pg (Aint a₀ a r) φ x - Pg (Aint a₀ b r) φ x - ∫ q in a..b, genF (a₀ q) (G q)‖
      = ‖Pg (Aint a₀ b r) (fun y => ψ₁ y - φ y - ψ₃ y) x +
          ∫ q in a..b, genF (a₀ q) (G b - G q)‖ := by
        rw [← hdiff, ← hI]; congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hR hIb
    _ = _ := by ring
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma Aint_decomp (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {t₁ r₁ t₂ r₂ : ℝ} (h₁ : t₁ ≤ r₁)
    (h₂ : t₂ ≤ r₂) : ∃ B₀ C₁ C₂ : E →L[ℝ] E, IsPSD B₀ ∧ IsPSD C₁ ∧ IsPSD C₂ ∧
      Aint a₀ t₁ r₁ = B₀ + C₁ ∧ Aint a₀ t₂ r₂ = B₀ + C₂ ∧
      ‖C₁‖ ≤ M * (|t₁ - t₂| + |r₁ - r₂|) ∧ ‖C₂‖ ≤ M * (|t₁ - t₂| + |r₁ - r₂|) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
  have kmax : ∀ x y : ℝ, max x y - x ≤ |x - y| := fun x y => by
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_sub_comm]; exact le_abs_self _
    · rw [max_eq_left h]; simp
  have kmin : ∀ x y : ℝ, x - min x y ≤ |x - y| := fun x y => by
    rcases le_total x y with h | h
    · rw [min_eq_left h]; simp
    · rw [min_eq_right h]; exact le_abs_self _
  set a := max t₁ t₂
  set b := min r₁ r₂
  by_cases hab : a ≤ b
  · have ha1 : t₁ ≤ a := le_max_left _ _
    have ha2 : t₂ ≤ a := le_max_right _ _
    have hb1 : b ≤ r₁ := min_le_left _ _
    have hb2 : b ≤ r₂ := min_le_right _ _
    refine ⟨Aint a₀ a b, Aint a₀ t₁ a + Aint a₀ b r₁, Aint a₀ t₂ a + Aint a₀ b r₂,
      Aint_psd ha hc hab, isPSD_add (Aint_psd ha hc ha1) (Aint_psd ha hc hb1),
      isPSD_add (Aint_psd ha hc ha2) (Aint_psd ha hc hb2), ?_, ?_, ?_, ?_⟩
    · rw [← Aint_add ha t₁ a r₁, ← Aint_add ha a b r₁]; abel
    · rw [← Aint_add ha t₂ a r₂, ← Aint_add ha a b r₂]; abel
    · refine (norm_add_le _ _).trans ?_
      refine (add_le_add (Aint_norm ha ha1) (Aint_norm ha hb1)).trans ?_
      rw [← mul_add]; gcongr
      · exact kmax t₁ t₂
      · exact kmin r₁ r₂
    · refine (norm_add_le _ _).trans ?_
      refine (add_le_add (Aint_norm ha ha2) (Aint_norm ha hb2)).trans ?_
      rw [← mul_add]; gcongr
      · simp only [a]; rw [max_comm, abs_sub_comm]; exact kmax t₂ t₁
      · simp only [b]; rw [min_comm, abs_sub_comm]; exact kmin r₂ r₁
  · push Not at hab
    refine ⟨0, Aint a₀ t₁ r₁, Aint a₀ t₂ r₂, isPSD_zero, Aint_psd ha hc h₁, Aint_psd ha hc h₂,
      by simp, by simp, ?_, ?_⟩
    · refine (Aint_norm ha h₁).trans ?_
      gcongr
      have := le_abs_self (t₁ - t₂); have := neg_abs_le (t₁ - t₂)
      have := le_abs_self (r₁ - r₂); have := neg_abs_le (r₁ - r₂)
      rcases le_total t₁ t₂ with h | h <;> rcases le_total r₁ r₂ with h' | h' <;>
        simp_all [a, b, max_eq_right, max_eq_left, min_eq_left, min_eq_right] <;> linarith
    · refine (Aint_norm ha h₂).trans ?_
      gcongr
      have := le_abs_self (t₁ - t₂); have := neg_abs_le (t₁ - t₂)
      have := le_abs_self (r₁ - r₂); have := neg_abs_le (r₁ - r₂)
      rcases le_total t₁ t₂ with h | h <;> rcases le_total r₁ r₂ with h' | h' <;>
        simp_all [a, b, max_eq_right, max_eq_left, min_eq_left, min_eq_right] <;> linarith
lemma contOn_of_modulus {X Y : Type*} [TopologicalSpace X] [SeminormedAddCommGroup Y] {f : X → Y}
    {S : Set X} (om : X → X → ℝ) (hom : ∀ x₀ ∈ S, ContinuousAt (om x₀) x₀ ∧ om x₀ x₀ = 0)
    (h : ∀ x₀ ∈ S, ∀ x ∈ S, ‖f x - f x₀‖ ≤ om x₀ x) : ContinuousOn f S := by
  intro x₀ hx₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Filter.Tendsto (om x₀) (nhdsWithin x₀ S) (nhds 0) := by
    have := (hom x₀ hx₀).1.tendsto.mono_left (nhdsWithin_le_nhds (s := S))
    rwa [(hom x₀ hx₀).2] at this
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h x₀ hx₀ x hx
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
lemma Pg_close (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {t₁ r₁ t₂ r₂ : ℝ} (h₁ : t₁ ≤ r₁)
    (h₂ : t₂ ≤ r₂) {ψ₁ ψ₂ : E → F} (hc₁ : Continuous ψ₁) (hc₂ : Continuous ψ₂) {S : ℝ}
    (hS₁ : ∀ y, ‖ψ₁ y‖ ≤ S) (hS₂ : ∀ y, ‖ψ₂ y‖ ≤ S) {L : ℝ} (hL0 : 0 ≤ L)
    (hL₁ : ∀ y z, ‖ψ₁ y - ψ₁ z‖ ≤ L * ‖y - z‖) (hL₂ : ∀ y z, ‖ψ₂ y - ψ₂ z‖ ≤ L * ‖y - z‖)
    {δ : ℝ} (hδ : ∀ y, ‖ψ₁ y - ψ₂ y‖ ≤ δ) (x₁ x₂ : E) :
    ‖Pg (Aint a₀ t₁ r₁) ψ₁ x₁ - Pg (Aint a₀ t₂ r₂) ψ₂ x₂‖ ≤
      2 * (L * (Real.sqrt (M * (|t₁ - t₂| + |r₁ - r₂|)) * mom d 1)) + δ + L * ‖x₁ - x₂‖ := by
  obtain ⟨B₀, C₁, C₂, hB₀, hC₁, hC₂, e₁, e₂, n₁, n₂⟩ := Aint_decomp ha hc h₁ h₂
  have hm1 : 0 ≤ mom d 1 := mom_nonneg 1
  rw [e₁, e₂]
  have k1 := (Pg_incr hB₀ hC₁ hc₁ hS₁ hL0 hL₁ x₁).trans
    (by gcongr : L * (Real.sqrt ‖C₁‖ * mom d 1) ≤
      L * (Real.sqrt (M * (|t₁ - t₂| + |r₁ - r₂|)) * mom d 1))
  have k4 := (Pg_incr hB₀ hC₂ hc₂ hS₂ hL0 hL₂ x₂).trans
    (by gcongr : L * (Real.sqrt ‖C₂‖ * mom d 1) ≤
      L * (Real.sqrt (M * (|t₁ - t₂| + |r₁ - r₂|)) * mom d 1))
  have k2 : ‖Pg B₀ ψ₁ x₁ - Pg B₀ ψ₂ x₁‖ ≤ δ := by
    rw [← Pg_sub hc₁ hc₂ hS₁ hS₂]; exact Pg_norm_le hδ B₀ x₁
  have k3 := Pg_lip hc₂ hS₂ hL₂ B₀ x₁ x₂
  rw [norm_sub_rev] at k4
  calc ‖Pg (B₀ + C₁) ψ₁ x₁ - Pg (B₀ + C₂) ψ₂ x₂‖
      = ‖(Pg (B₀ + C₁) ψ₁ x₁ - Pg B₀ ψ₁ x₁) + (Pg B₀ ψ₁ x₁ - Pg B₀ ψ₂ x₁) +
          (Pg B₀ ψ₂ x₁ - Pg B₀ ψ₂ x₂) + (Pg B₀ ψ₂ x₂ - Pg (B₀ + C₂) ψ₂ x₂)‖ := by
        congr 1; abel
    _ ≤ ‖Pg (B₀ + C₁) ψ₁ x₁ - Pg B₀ ψ₁ x₁‖ + ‖Pg B₀ ψ₁ x₁ - Pg B₀ ψ₂ x₁‖ +
          ‖Pg B₀ ψ₂ x₁ - Pg B₀ ψ₂ x₂‖ + ‖Pg B₀ ψ₂ x₂ - Pg (B₀ + C₂) ψ₂ x₂‖ := norm_add₄_le
    _ ≤ _ := by linarith
noncomputable def J (a₀ : ℝ → E →L[ℝ] E) (H : ℝ × E → F) (t τ : ℝ) (x : E) : F :=
  Pg (Aint a₀ t (t + τ)) (fun y => H (t + τ, y)) x
def LipBdd (H : ℝ × E → F) (L S : ℝ) : Prop :=
  0 ≤ L ∧ (∀ p q, ‖H p - H q‖ ≤ L * ‖p - q‖) ∧ ∀ p, ‖H p‖ ≤ S
lemma LipBdd.cont {H : ℝ × E → F} {L S : ℝ} (hH : LipBdd H L S) : Continuous H :=
  (LipschitzWith.of_dist_le_mul (f := H) (K := ⟨L, hH.1⟩) fun p q => by
    rw [dist_eq_norm, dist_eq_norm]; exact hH.2.1 p q).continuous
lemma LipBdd.slice {H : ℝ × E → F} {L S : ℝ} (hH : LipBdd H L S) (r : ℝ) :
    Continuous (fun y => H (r, y)) ∧ (∀ y, ‖H (r, y)‖ ≤ S) ∧
      ∀ y z, ‖H (r, y) - H (r, z)‖ ≤ L * ‖y - z‖ := by
  refine ⟨hH.cont.comp (by fun_prop), fun y => hH.2.2 _, fun y z => ?_⟩
  have := hH.2.1 (r, y) (r, z)
  simpa [Prod.norm_def] using this
lemma LipBdd.slice_diff {H : ℝ × E → F} {L S : ℝ} (hH : LipBdd H L S) (r r' : ℝ) (y : E) :
    ‖H (r, y) - H (r', y)‖ ≤ L * |r - r'| := by
  have := hH.2.1 (r, y) (r', y)
  simpa [Prod.norm_def] using this
lemma J_close (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {H : ℝ × E → F} {L S : ℝ}
    (hH : LipBdd H L S) {t₁ τ₁ t₂ τ₂ : ℝ} (h₁ : 0 ≤ τ₁) (h₂ : 0 ≤ τ₂) (x₁ x₂ : E) :
    ‖J a₀ H t₁ τ₁ x₁ - J a₀ H t₂ τ₂ x₂‖ ≤
      2 * (L * (Real.sqrt (M * (|t₁ - t₂| + |t₁ + τ₁ - (t₂ + τ₂)|)) * mom d 1)) +
        L * |t₁ + τ₁ - (t₂ + τ₂)| + L * ‖x₁ - x₂‖ := by
  obtain ⟨c₁, s₁, l₁⟩ := hH.slice (t₁ + τ₁)
  obtain ⟨c₂, s₂, l₂⟩ := hH.slice (t₂ + τ₂)
  exact Pg_close ha hc (by linarith) (by linarith) c₁ c₂ s₁ s₂ hH.1 l₁ l₂
    (fun y => hH.slice_diff _ _ y) x₁ x₂
lemma J_contOn (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {H : ℝ × E → F} {L S : ℝ}
    (hH : LipBdd H L S) :
    ContinuousOn (fun p : ℝ × ℝ × E => J a₀ H p.1 p.2.1 p.2.2) {p | 0 ≤ p.2.1} := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
  refine contOn_of_modulus (fun p₀ p => 2 * (L * (Real.sqrt (M * (|p.1 - p₀.1| +
      |p.1 + p.2.1 - (p₀.1 + p₀.2.1)|)) * mom d 1)) +
        L * |p.1 + p.2.1 - (p₀.1 + p₀.2.1)| + L * ‖p.2.2 - p₀.2.2‖) (fun p₀ _ => ⟨?_, ?_⟩)
    (fun p₀ hp₀ p hp => J_close ha hc hH hp hp₀ _ _)
  · exact Continuous.continuousAt (by fun_prop)
  · simp
lemma J_norm_le {H : ℝ × E → F} {L S : ℝ} (hH : LipBdd H L S) (t τ : ℝ) (x : E) :
    ‖J a₀ H t τ x‖ ≤ S :=
  Pg_norm_le (hH.slice (t + τ)).2.1 _ x
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
noncomputable def U (a₀ : ℝ → E →L[ℝ] E) (lam : ℝ) (H : ℝ × E → F) (t : ℝ) (x : E) : F :=
  ∫ τ in Set.Ioi (0:ℝ), Real.exp (-lam * τ) • J a₀ H t τ x
section
variable (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {H : ℝ × EuclideanSpace ℝ (Fin d) → F} {L S : ℝ} (hH : LipBdd H L S)
include ha hc hH
lemma J_cont_tx {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (fun z : ℝ × E => J a₀ H z.1 τ z.2) :=
  (J_contOn ha hc hH).comp_continuous (f := fun z : ℝ × E => (z.1, τ, z.2)) (by fun_prop)
    (fun _ => hτ)
lemma J_contOn_tau (t : ℝ) (x : E) : ContinuousOn (fun τ => J a₀ H t τ x) (Set.Ici 0) :=
  (J_contOn ha hc hH).comp (f := fun τ : ℝ => (t, τ, x)) (by fun_prop : Continuous _).continuousOn
    (fun _ hτ => hτ)
lemma U_aesm (lam : ℝ) (t : ℝ) (x : E) :
    AEStronglyMeasurable (fun τ => Real.exp (-lam * τ) • J a₀ H t τ x)
      (volume.restrict (Set.Ioi 0)) :=
  ((by fun_prop : Continuous fun τ : ℝ => Real.exp (-lam * τ)).continuousOn.smul
    ((J_contOn_tau ha hc hH t x).mono Set.Ioi_subset_Ici_self)).aestronglyMeasurable
    measurableSet_Ioi
lemma U_integrable {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (x : E) :
    Integrable (fun τ => Real.exp (-lam * τ) • J a₀ H t τ x) (volume.restrict (Set.Ioi 0)) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hlam).mul_const S)
    (U_aesm ha hc hH lam t x) (Filter.Eventually.of_forall fun τ => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  gcongr
  exact J_norm_le hH t τ x
lemma U_cont {lam : ℝ} (hlam : 0 < lam) :
    Continuous (fun z : ℝ × E => U a₀ lam H z.1 z.2) := by
  refine continuous_of_dominated (bound := fun τ => Real.exp (-lam * τ) * S)
    (fun z => U_aesm ha hc hH lam z.1 z.2) (fun z => Filter.Eventually.of_forall fun τ => ?_)
    ((exp_neg_integrableOn_Ioi 0 hlam).mul_const S) ?_
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr
    exact J_norm_le hH _ τ _
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun τ hτ => ?_)
    exact continuous_const.smul (J_cont_tx ha hc hH (le_of_lt hτ))
lemma U_norm_le {lam : ℝ} (hlam : 0 < lam) (t : ℝ) (x : E) :
    ‖U a₀ lam H t x‖ ≤ ∫ τ in Set.Ioi (0:ℝ), Real.exp (-lam * τ) * S := by
  refine norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hlam).mul_const S)
    (Filter.Eventually.of_forall fun τ => ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr
    exact J_norm_le hH _ τ _
lemma U_hasFDerivAt {lam : ℝ} (hlam : 0 < lam) {H' : ℝ × E → E →L[ℝ] F} {L' S' : ℝ}
    (hH' : LipBdd H' L' S') (hd : ∀ r y, HasFDerivAt (fun y => H (r, y)) (H' (r, y)) y)
    (t : ℝ) (x : E) : HasFDerivAt (fun x => U a₀ lam H t x) (U a₀ lam H' t x) x := by
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume.restrict (Set.Ioi 0))
    (s := Set.univ) (F := fun x τ => Real.exp (-lam * τ) • J a₀ H t τ x)
    (F' := fun x τ => Real.exp (-lam * τ) • J a₀ H' t τ x) (x₀ := x)
    (bound := fun τ => Real.exp (-lam * τ) * S') Filter.univ_mem
    (Filter.Eventually.of_forall fun x => U_aesm ha hc hH lam t x) (U_integrable ha hc hH hlam t x)
    (U_aesm ha hc hH' lam t x)
    (Filter.Eventually.of_forall fun τ x _ => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      gcongr
      exact J_norm_le hH' _ τ _)
    ((exp_neg_integrableOn_Ioi 0 hlam).mul_const S')
    (Filter.Eventually.of_forall fun τ x _ => ?_)
  · exact key
  · refine HasFDerivAt.const_smul ?_ _
    obtain ⟨c₁, s₁, l₁⟩ := hH.slice (t + τ)
    obtain ⟨c₁', s₁', l₁'⟩ := hH'.slice (t + τ)
    have hdiff : Differentiable ℝ (fun y => H (t + τ, y)) := fun y => (hd _ y).differentiableAt
    have hf : fderiv ℝ (fun y => H (t + τ, y)) = fun y => H' (t + τ, y) :=
      funext fun y => (hd _ y).fderiv
    have := hasFDerivAt_Pg hdiff (by rw [hf]; exact c₁') (S₁ := S') (by rw [hf]; exact s₁') s₁
      (Aint a₀ t (t + τ)) x
    rw [hf] at this
    exact this
end
noncomputable def Dy (H : ℝ × E → F) : ℝ × E → E →L[ℝ] F :=
  fun p => (fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ E)
lemma hasFDerivAt_slice {H : ℝ × E → F} (h1 : Differentiable ℝ H) (r : ℝ) (y : E) :
    HasFDerivAt (fun y => H (r, y)) (Dy H (r, y)) y :=
  (h1 (r, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right r y)
lemma scs_lipbdd {H : ℝ × E → F} (h1 : ContDiff ℝ ∞ H) (h2 : HasCompactSupport H) :
    ∃ L S, LipBdd H L S := by
  obtain ⟨S, hS⟩ := h1.continuous.bounded_above_of_compact_support h2
  obtain ⟨L, hL⟩ := (h1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (h2.fderiv (𝕜 := ℝ))
  refine ⟨max L 0, S, le_max_right _ _, fun p q => ?_, hS⟩
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun x _ => (h1.differentiable (by simp)) x) (fun x _ => (hL x).trans (le_max_left _ _))
    convex_univ (Set.mem_univ q) (Set.mem_univ p)
lemma Dy_scs {H : ℝ × E → F} (h1 : ContDiff ℝ ∞ H) (h2 : HasCompactSupport H) :
    ContDiff ℝ ∞ (Dy H) ∧ HasCompactSupport (Dy H) := by
  refine ⟨((contDiff_infty_iff_fderiv.1 h1).2).clm_comp contDiff_const, ?_⟩
  exact (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × E →L[ℝ] F =>
    L.comp (ContinuousLinearMap.inr ℝ ℝ E)) (by simp)
lemma U_hasFDerivAt_scs (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam)
    {H : ℝ × E → F} (h1 : ContDiff ℝ ∞ H) (h2 : HasCompactSupport H) (t : ℝ) (x : E) :
    HasFDerivAt (fun x => U a₀ lam H t x) (U a₀ lam (Dy H) t x) x := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  obtain ⟨L', S', hH'⟩ := scs_lipbdd (Dy_scs h1 h2).1 (Dy_scs h1 h2).2
  exact U_hasFDerivAt ha hc hH hlam hH' (hasFDerivAt_slice (h1.differentiable (by simp))) t x
lemma fderiv_U (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam)
    {H : ℝ × E → F} (h1 : ContDiff ℝ ∞ H) (h2 : HasCompactSupport H) (t : ℝ) :
    fderiv ℝ (fun x => U a₀ lam H t x) = fun x => U a₀ lam (Dy H) t x :=
  funext fun x => (U_hasFDerivAt_scs ha hc hlam h1 h2 t x).fderiv
lemma U_contDiff (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (H : ℝ × E → F), ContDiff ℝ ∞ H → HasCompactSupport H → ∀ t,
        ContDiff ℝ n (fun x => U a₀ lam H t x) := by
  induction n with
  | zero =>
    intro F _ _ _ H h1 h2 t
    obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
    have h3 : Continuous fun x : E => (t, x) := continuous_const.prodMk continuous_id
    have h4 := (U_cont ha hc hH hlam).comp h3
    exact contDiff_zero.2 h4
  | succ n ih =>
    intro F _ _ _ H h1 h2 t
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (U_hasFDerivAt_scs ha hc hlam h1 h2 t x).differentiableAt, by simp, ?_⟩
    rw [fderiv_U ha hc hlam h1 h2 t]
    exact ih (Dy H) (Dy_scs h1 h2).1 (Dy_scs h1 h2).2 t
lemma U_contDiff_top (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (H : ℝ × E → F) (h1 : ContDiff ℝ ∞ H) (h2 : HasCompactSupport H) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => U a₀ lam H t x) :=
  contDiff_infty.2 fun n => U_contDiff ha hc hlam n H h1 h2 t
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff
namespace EthierKurtz.AN
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
noncomputable def Q (a₀ : ℝ → E →L[ℝ] E) (H : ℝ × E → F) (x : E) (t r : ℝ) : F :=
  Pg (Aint a₀ t (max t r)) (fun y => H (r, y)) x
lemma J_eq_Q (H : ℝ × E → F) (t τ : ℝ) (hτ : 0 ≤ τ) (x : E) :
    J a₀ H t τ x = Q a₀ H x t (t + τ) := by
  simp [J, Q, max_eq_right (by linarith : t ≤ t + τ)]
lemma Q_of_le (H : ℝ × E → F) (x : E) {t r : ℝ} (h : r ≤ t) : Q a₀ H x t r = H (r, x) := by
  simp [Q, max_eq_left h, Pg_zero]
lemma U_eq_r (lam : ℝ) (H : ℝ × E → F) (t : ℝ) (x : E) :
    U a₀ lam H t x = ∫ r, Set.indicator (Set.Ioi t)
      (fun r => Real.exp (-lam * (r - t)) • Q a₀ H x t r) r := by
  rw [U, ← integral_indicator measurableSet_Ioi]
  rw [← integral_sub_right_eq_self (μ := volume) _ t]
  congr 1; funext r
  by_cases hr : t < r
  · have h1 : r - t ∈ Set.Ioi (0:ℝ) := by simp only [Set.mem_Ioi]; linarith
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem (by simpa using hr),
      J_eq_Q H t (r - t) (le_of_lt h1)]
    congr 2; ring
  · have h1 : r - t ∉ Set.Ioi (0:ℝ) := by simp only [Set.mem_Ioi]; linarith
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (by simpa using hr)]
lemma U_eq_set (lam : ℝ) (H : ℝ × E → F) (t : ℝ) (x : E) :
    U a₀ lam H t x = ∫ r in Set.Ioi t, Real.exp (-lam * (r - t)) • Q a₀ H x t r := by
  rw [U_eq_r, integral_indicator measurableSet_Ioi]
lemma Q_cont (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {H : ℝ × E → F} {L S : ℝ} (hH : LipBdd H L S)
    (x : E) : Continuous (fun p : ℝ × ℝ => Q a₀ H x p.1 p.2) := by
  rw [← continuousOn_univ]
  refine contOn_of_modulus (fun p₀ p => 2 * (L * (Real.sqrt (M * (|p.1 - p₀.1| +
      |max p.1 p.2 - max p₀.1 p₀.2|)) * mom d 1)) + L * |p.2 - p₀.2| + L * ‖x - x‖)
    (fun p₀ _ => ⟨Continuous.continuousAt (by fun_prop), by simp⟩) (fun p₀ _ p _ => ?_)
  obtain ⟨c₁, s₁, l₁⟩ := hH.slice p.2
  obtain ⟨c₂, s₂, l₂⟩ := hH.slice p₀.2
  exact Pg_close ha hc (le_max_left _ _) (le_max_left _ _) c₁ c₂ s₁ s₂ hH.1 l₁ l₂
    (fun y => hH.slice_diff _ _ y) x x
lemma fderiv_slice {H : ℝ × E → F} (h1 : Differentiable ℝ H) (r : ℝ) :
    fderiv ℝ (fun y => H (r, y)) = fun y => Dy H (r, y) :=
  funext fun y => (hasFDerivAt_slice h1 r y).fderiv
lemma fderiv2_slice {H : ℝ × E → F} (h1 : ContDiff ℝ ∞ H) (h2 : HasCompactSupport H) (r : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => H (r, y))) = fun y => Dy (Dy H) (r, y) := by
  rw [fderiv_slice (h1.differentiable (by simp)) r,
    fderiv_slice ((Dy_scs h1 h2).1.differentiable (by simp)) r]
noncomputable def Gk (a₀ : ℝ → E →L[ℝ] E) (h : ℝ × E → ℝ) (x : E) (q r : ℝ) : ℝ :=
  if q ≤ r then genF (a₀ q) (Q a₀ (Dy (Dy h)) x q r) else 0
section
variable (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (h1 : ContDiff ℝ ∞ h) (h2 : HasCompactSupport h) (x : EuclideanSpace ℝ (Fin d))
include ha hc h1 h2
lemma Gk_sm : StronglyMeasurable (fun p : ℝ × ℝ => Gk a₀ h x p.1 p.2) := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => genF (a₀ p.1) (Q a₀ (Dy (Dy h)) x p.1 p.2)) := by
    have hQ := Q_cont ha hc hH x
    refine Measurable.stronglyMeasurable ?_
    unfold genF
    refine Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => ?_) _
    refine Measurable.mul ?_ ?_
    · have e1 : Measurable fun p : ℝ × ℝ => a₀ p.1 (EuclideanSpace.single j 1) :=
        (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).continuous.measurable.comp
          (ha.1.comp measurable_fst)
      exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.measurable.comp e1
    · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1)).continuous.comp
          hQ)).measurable
  exact StronglyMeasurable.ite (measurableSet_le measurable_fst measurable_snd) hm
    stronglyMeasurable_const
lemma Gk_bound : ∃ C, 0 ≤ C ∧ ∀ q r, |Gk a₀ h x q r| ≤ C := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
  have hS : 0 ≤ S := (norm_nonneg _).trans (hH.2.2 0)
  refine ⟨(1 / 2) * (d : ℝ) ^ 2 * (M * S), by positivity, fun q r => ?_⟩
  unfold Gk; split_ifs
  · refine (genF_abs_le _ _).trans ?_
    gcongr
    · exact ha.2.2.2 q
    · exact Pg_norm_le (hH.slice r).2.1 _ x
  · rw [abs_zero]; positivity
lemma BKfull {s t r : ℝ} (hst : s ≤ t) (hsr : s < r) :
    Q a₀ h x s r - Q a₀ h x t r = ∫ q in s..t, Gk a₀ h x q r := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  obtain ⟨L₂, S₂, hH₂⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  have hφ : ContDiff ℝ 2 (fun y => h (r, y)) :=
    (h1.comp (contDiff_const.prodMk contDiff_id)).of_le (by exact WithTop.coe_le_coe.2 le_top)
  have hD := fderiv2_slice h1 h2 r
  have hS : ∀ y, |h (r, y)| ≤ S := fun y => by rw [← Real.norm_eq_abs]; exact hH.2.2 _
  have hK : ∀ y z, ‖fderiv ℝ (fderiv ℝ (fun y => h (r, y))) y -
      fderiv ℝ (fderiv ℝ (fun y => h (r, y))) z‖ ≤ L₂ * ‖y - z‖ := by
    rw [hD]; exact (hH₂.slice r).2.2
  have hS₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ (fun y => h (r, y))) y‖ ≤ S₂ := by
    rw [hD]; exact (hH₂.slice r).2.1
  rcases le_total t r with htr | hrt
  · have := BK ha hc hφ hS hH₂.1 hK hS₂ x hst htr
    rw [hD] at this
    simp only [Q, max_eq_right (hst.trans htr), max_eq_right htr]
    rw [this]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [Set.uIcc_of_le hst] at hq
    simp only [Gk, if_pos (hq.2.trans htr), Q, max_eq_right (hq.2.trans htr)]
  · have := BK ha hc hφ hS hH₂.1 hK hS₂ x (le_of_lt hsr) le_rfl
    rw [hD] at this
    have e1 : Q a₀ h x t r = Pg (Aint a₀ r r) (fun y => h (r, y)) x := by
      rw [Q_of_le h x hrt, Aint_self, Pg_zero]
    rw [e1]
    simp only [Q, max_eq_right (le_of_lt hsr)]
    rw [this]
    have hint : ∀ a b, IntervalIntegrable (fun q => Gk a₀ h x q r) volume a b := by
      intro a b
      obtain ⟨C, -, hC⟩ := Gk_bound ha hc h1 h2 x
      refine (intervalIntegrable_const (c := C)).mono_fun
        ((Gk_sm ha hc h1 h2 x).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => ?_)
      simpa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ C from (abs_nonneg _).trans (hC 0 0))]
        using hC q r
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint s r) (hint r t)]
    have hz : ∫ q in r..t, Gk a₀ h x q r = 0 := by
      rw [intervalIntegral.integral_of_le hrt]
      refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => ?_
      simp [Gk, not_le.2 hq.1]
    rw [hz, add_zero]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [Set.uIcc_of_le (le_of_lt hsr)] at hq
    simp only [Gk, if_pos hq.2, Q, max_eq_right hq.2]
end
lemma diffOp_eq {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (C : E →L[ℝ] E) :
    diffusionOperator (fun _ => C) (fun _ => 0) f x = genF C (fderiv ℝ (fderiv ℝ f) x) := by
  simp only [diffusionOperator, map_zero, add_zero, genF]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [fderiv_clm_apply hf (differentiableAt_const _)]
  simp
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff
namespace EthierKurtz.AN
set_option synthInstance.maxHeartbeats 400000
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
lemma measurable_genF {α : Type*} [MeasurableSpace α] {f : α → E →L[ℝ] E} (hf : Measurable f)
    {g : α → E →L[ℝ] E →L[ℝ] ℝ} (hg : Measurable g) : Measurable fun q => genF (f q) (g q) := by
  unfold genF
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_) _
  refine Measurable.mul ?_ ?_
  · have e1 : Measurable fun q => f q (EuclideanSpace.single j 1) :=
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)).continuous.measurable.comp hf
    exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i).continuous.measurable.comp e1
  · exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (EuclideanSpace.single i 1)).continuous).measurable.comp hg
lemma genF_smul (C : E →L[ℝ] E) (a : ℝ) (F : E →L[ℝ] E →L[ℝ] ℝ) :
    genF C (a • F) = a * genF C F := by
  rw [← genFR_apply, ← genFR_apply, (genFR C).map_smul, smul_eq_mul]
lemma integrable_ind_exp {lam : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : ∀ r, |f r| ≤ C) (a : ℝ) :
    Integrable (Set.indicator (Set.Ioi a) (fun r => Real.exp (-lam * r) * f r)) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi a hlam).mul_const C)
    (((by fun_prop : Continuous fun r : ℝ => Real.exp (-lam * r)).aestronglyMeasurable.mul
      hf).restrict) (Filter.Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  exact hC r
section
variable (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam)
  {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (h1 : ContDiff ℝ ∞ h) (h2 : HasCompactSupport h) (x : EuclideanSpace ℝ (Fin d))
include ha hc hlam h1 h2
lemma W_eq (t : ℝ) : Real.exp (-lam * t) * U a₀ lam h t x =
    ∫ r, Set.indicator (Set.Ioi t) (fun r => Real.exp (-lam * r) * Q a₀ h x t r) r := by
  rw [U_eq_r, ← integral_const_mul]
  congr 1; funext r
  by_cases hr : r ∈ Set.Ioi t
  · simp only [Set.indicator_of_mem hr, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  · simp [Set.indicator_of_notMem hr]
lemma Q_bdd : ∃ C, ∀ t r, |Q a₀ h x t r| ≤ C := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  exact ⟨S, fun t r => by rw [← Real.norm_eq_abs]; exact Pg_norm_le (hH.slice r).2.1 _ x⟩
lemma Q_cont_r (t : ℝ) : Continuous fun r => Q a₀ h x t r := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  have h3 : Continuous fun r : ℝ => (t, r) := continuous_const.prodMk continuous_id
  have h4 := (Q_cont ha hc hH x).comp h3
  exact h4
lemma Wdiff1 {s t : ℝ} (hst : s ≤ t) :
    (∫ r, Set.indicator (Set.Ioi s) (fun r => Real.exp (-lam * r) * Q a₀ h x s r) r) -
      ∫ r, Set.indicator (Set.Ioi t) (fun r => Real.exp (-lam * r) * Q a₀ h x t r) r =
    (∫ r, Set.indicator (Set.Ioi s)
      (fun r => Real.exp (-lam * r) * (Q a₀ h x s r - Q a₀ h x t r)) r) +
      ∫ q in s..t, Real.exp (-lam * q) * h (q, x) := by
  obtain ⟨C, hC⟩ := Q_bdd ha hc hlam h1 h2 x
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  have i1 := integrable_ind_exp hlam (Q_cont_r ha hc hlam h1 h2 x s).aestronglyMeasurable
    (hC s) s
  have i2 := integrable_ind_exp hlam (Q_cont_r ha hc hlam h1 h2 x t).aestronglyMeasurable
    (hC t) s
  have i3 : Integrable (Set.indicator (Set.Ioc s t) (fun r => Real.exp (-lam * r) * h (r, x))) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (Continuous.integrableOn_Ioc (by
      exact (by fun_prop : Continuous fun r : ℝ => Real.exp (-lam * r)).mul
        (hH.cont.comp (continuous_id.prodMk continuous_const))))
  have e1 : (fun r => Set.indicator (Set.Ioi t) (fun r => Real.exp (-lam * r) * Q a₀ h x t r) r) =
      fun r => Set.indicator (Set.Ioi s) (fun r => Real.exp (-lam * r) * Q a₀ h x t r) r -
        Set.indicator (Set.Ioc s t) (fun r => Real.exp (-lam * r) * h (r, x)) r := by
    funext r
    by_cases hrs : s < r
    · by_cases hrt : t < r
      · simp [Set.indicator, hrs, hrt, not_le.2 hrt]
      · push Not at hrt
        simp [Set.indicator, hrs, not_lt.2 hrt, hrt, Q_of_le h x hrt]
    · push Not at hrs
      simp [Set.indicator, not_lt.2 hrs, not_lt.2 (hrs.trans hst), (not_lt.2 hrs)]
  rw [e1, integral_sub i2 i3, intervalIntegral.integral_of_le hst,
    ← integral_indicator measurableSet_Ioc]
  have e2 : (fun r => Set.indicator (Set.Ioi s)
      (fun r => Real.exp (-lam * r) * (Q a₀ h x s r - Q a₀ h x t r)) r) =
      fun r => Set.indicator (Set.Ioi s) (fun r => Real.exp (-lam * r) * Q a₀ h x s r) r -
        Set.indicator (Set.Ioi s) (fun r => Real.exp (-lam * r) * Q a₀ h x t r) r := by
    funext r; by_cases hr : r ∈ Set.Ioi s
    · simp [Set.indicator_of_mem hr, mul_sub]
    · simp [Set.indicator_of_notMem hr]
  rw [e2, integral_sub i1 i2]
  ring
lemma inner_r (q : ℝ) :
    ∫ r, Set.indicator (Set.Ioi q) (fun r => Real.exp (-lam * r) *
      genF (a₀ q) (Q a₀ (Dy (Dy h)) x q r)) r =
    Real.exp (-lam * q) * genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x) := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  have hQc : Continuous fun r => Q a₀ (Dy (Dy h)) x q r := by
    have h3 : Continuous fun r : ℝ => (q, r) := continuous_const.prodMk continuous_id
    have h4 := (Q_cont ha hc hH x).comp h3
    exact h4
  have hon : IntegrableOn (fun r => Real.exp (-lam * (r - q)) • Q a₀ (Dy (Dy h)) x q r)
      (Set.Ioi q) := by
    have hi : IntegrableOn (fun r => Real.exp (-lam * (r - q)) * S) (Set.Ioi q) := by
      have := (exp_neg_integrableOn_Ioi q hlam).mul_const (Real.exp (lam * q) * S)
      refine IntegrableOn.congr_fun this (fun r _ => ?_) measurableSet_Ioi
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    refine Integrable.mono' hi
      (((by fun_prop : Continuous fun r : ℝ => Real.exp (-lam * (r - q))).smul
        hQc).aestronglyMeasurable) (Filter.Eventually.of_forall fun r => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    gcongr
    exact Pg_norm_le (hH.slice r).2.1 _ x
  rw [U_eq_set, ← genFR_apply, ← (genFR (a₀ q)).integral_comp_comm hon, ← integral_const_mul,
    integral_indicator measurableSet_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [map_smul, genFR_apply, smul_eq_mul]
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
lemma Wdiff2 {s t : ℝ} (hst : s ≤ t) :
    (∫ r, Set.indicator (Set.Ioi s)
      (fun r => Real.exp (-lam * r) * (Q a₀ h x s r - Q a₀ h x t r)) r) =
    ∫ q in s..t, Real.exp (-lam * q) * genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x) := by
  obtain ⟨C, hC0, hC⟩ := Gk_bound ha hc h1 h2 x
  set e : ℝ → ℝ := Set.indicator (Set.Ioi s) (fun r => Real.exp (-lam * r)) with he
  have hei : Integrable e := by
    have := integrable_ind_exp hlam (f := fun _ => (1:ℝ)) aestronglyMeasurable_const
      (C := 1) (fun _ => by simp) s
    simpa [e] using this
  have hem : Measurable e := (by fun_prop : Measurable fun r : ℝ => Real.exp (-lam * r)).indicator
    measurableSet_Ioi
  have hpt : (fun r => Set.indicator (Set.Ioi s)
      (fun r => Real.exp (-lam * r) * (Q a₀ h x s r - Q a₀ h x t r)) r) =
      fun r => ∫ q in Set.Ioc s t, e r * Gk a₀ h x q r := by
    funext r
    by_cases hr : r ∈ Set.Ioi s
    · rw [Set.indicator_of_mem hr, integral_const_mul, BKfull ha hc h1 h2 x hst hr,
        intervalIntegral.integral_of_le hst]
      simp [e, Set.indicator_of_mem hr]
    · simp [e, Set.indicator_of_notMem hr]
  rw [hpt]
  have hF : Integrable (Function.uncurry fun r q => e r * Gk a₀ h x q r)
      (volume.prod (volume.restrict (Set.Ioc s t))) := by
    refine Integrable.mono' ((hei.mul_const C).mul_prod (integrable_const (1:ℝ))) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · have hG := (Gk_sm ha hc h1 h2 x).comp_measurable measurable_swap
      exact ((hem.comp measurable_fst).stronglyMeasurable.mul hG).aestronglyMeasurable
    · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, mul_one]
      have : 0 ≤ e p.1 := by simp only [e, Set.indicator]; split_ifs <;> positivity
      rw [abs_of_nonneg this]
      gcongr
      exact hC p.2 p.1
  rw [integral_integral_swap hF, intervalIntegral.integral_of_le hst]
  refine setIntegral_congr_fun measurableSet_Ioc fun q hq => ?_
  rw [← inner_r ha hc hlam h1 h2 x q]
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ∉ ({q} : Set ℝ) :=
    (Set.countable_singleton q).ae_notMem volume
  refine integral_congr_ae (hne.mono fun r hr => ?_)
  have hr' : r ≠ q := by simpa using hr
  simp only [e, Gk, Set.indicator, Set.mem_Ioi]
  by_cases hqr : q ≤ r
  · have h5 : s < r := lt_of_lt_of_le hq.1 hqr
    have h6 : q < r := lt_of_le_of_ne hqr (Ne.symm hr')
    simp [h5, hqr, h6]
  · have : ¬ q < r := fun h' => hqr h'.le
    simp [hqr, this]
end
end EthierKurtz.AN
end
section
open MeasureTheory
namespace EthierKurtz.AN
lemma integral_lam_exp (lam a b : ℝ) :
    ∫ q in a..b, lam * Real.exp (lam * q) = Real.exp (lam * b) - Real.exp (lam * a) := by
  have hd : ∀ q, HasDerivAt (fun q => Real.exp (lam * q)) (lam * Real.exp (lam * q)) q := by
    intro q
    have := ((hasDerivAt_id q).const_mul lam).exp
    simpa [mul_comm] using this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)]
  exact (by fun_prop : Continuous fun q => lam * Real.exp (lam * q)).intervalIntegrable _ _
lemma exp_transfer {lam : ℝ} {u g : ℝ → ℝ} (hu : Continuous u) (hgm : Measurable g) {C : ℝ}
    (hgC : ∀ q, |g q| ≤ C)
    (hW : ∀ s t, s ≤ t → Real.exp (-lam * s) * u s - Real.exp (-lam * t) * u t =
      ∫ q in s..t, Real.exp (-lam * q) * g q) {s t : ℝ} (hst : s ≤ t) :
    u t - u s = ∫ q in s..t, (lam * u q - g q) := by
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b =>
    (intervalIntegrable_const (c := C)).mono_fun hgm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        simpa [Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans (hgC 0))] using hgC q)
  set Fp : ℝ → ℝ := fun p => Real.exp (-lam * p) * g p with hFp
  have hFm : Measurable Fp := (by fun_prop : Measurable fun p : ℝ => Real.exp (-lam * p)).mul hgm
  have hFi : ∀ a b, IntervalIntegrable Fp volume a b := fun a b =>
    (hgi a b).continuousOn_mul (by fun_prop : Continuous fun p : ℝ => Real.exp (-lam * p)).continuousOn
  have hA : ∀ q ∈ Set.uIcc s t, lam * u q = lam * Real.exp (lam * q) * (Real.exp (-lam * t) * u t)
      + lam * Real.exp (lam * q) * ∫ p in q..t, Fp p := by
    intro q hq
    rw [Set.uIcc_of_le hst] at hq
    have := hW q t hq.2
    have e : u q = Real.exp (lam * q) * (Real.exp (-lam * q) * u q) := by
      rw [← mul_assoc, ← Real.exp_add, show lam * q + -lam * q = 0 by ring, Real.exp_zero, one_mul]
    rw [e, show Real.exp (-lam * q) * u q = Real.exp (-lam * t) * u t + ∫ p in q..t, Fp p by
      rw [← this]; ring]
    ring
  have hC : ∫ q in s..t, lam * Real.exp (lam * q) * ∫ p in q..t, Fp p =
      ∫ p in s..t, Fp p * (Real.exp (lam * p) - Real.exp (lam * s)) := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    have e1 : ∀ q ∈ Set.Ioc s t, lam * Real.exp (lam * q) * ∫ p in q..t, Fp p =
        ∫ p in Set.Ioc s t, lam * Real.exp (lam * q) * Set.indicator (Set.Ioi q) Fp p := by
      intro q hq
      have hset : Set.Ioc s t ∩ Set.Ioi q = Set.Ioc q t := by
        ext p; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi]
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨lt_trans hq.1 h1, h2⟩, h1⟩
      rw [integral_const_mul, setIntegral_indicator measurableSet_Ioi, hset,
        intervalIntegral.integral_of_le hq.2]
    rw [setIntegral_congr_fun measurableSet_Ioc e1]
    have hint : Integrable (Function.uncurry fun q p =>
        lam * Real.exp (lam * q) * Set.indicator (Set.Ioi q) Fp p)
        ((volume.restrict (Set.Ioc s t)).prod (volume.restrict (Set.Ioc s t))) := by
      have i1 : Integrable (fun q => |lam| * Real.exp (lam * q)) (volume.restrict (Set.Ioc s t)) :=
        (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
      have i2 : Integrable (fun p => |Fp p|) (volume.restrict (Set.Ioc s t)) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 (hFi s t)).abs
      refine Integrable.mono' (i1.mul_prod i2) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · refine Measurable.aestronglyMeasurable ?_
        have : Measurable fun z : ℝ × ℝ => Set.indicator (Set.Ioi z.1) Fp z.2 := by
          have e : (fun z : ℝ × ℝ => Set.indicator (Set.Ioi z.1) Fp z.2) =
              fun z => if z.1 < z.2 then Fp z.2 else 0 := by
            funext z; simp [Set.indicator]
          rw [e]
          exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
            (hFm.comp measurable_snd) measurable_const
        exact ((by fun_prop : Measurable fun z : ℝ × ℝ => lam * Real.exp (lam * z.1))).mul this
      · have hind : |Set.indicator (Set.Ioi z.1) Fp z.2| ≤ |Fp z.2| := by
          unfold Set.indicator; split_ifs <;> simp
        simp only [Function.uncurry, Real.norm_eq_abs]
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left hind (by positivity)
    rw [integral_integral_swap hint]
    refine setIntegral_congr_fun measurableSet_Ioc fun p hp => ?_
    have e2 : (fun q => lam * Real.exp (lam * q) * Set.indicator (Set.Ioi q) Fp p) =
        fun q => Fp p * Set.indicator (Set.Iio p) (fun q => lam * Real.exp (lam * q)) q := by
      funext q; simp only [Set.indicator, Set.mem_Ioi, Set.mem_Iio]; split_ifs <;> ring
    have hset : Set.Ioc s t ∩ Set.Iio p = Set.Ioo s p := by
      ext q; simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.le.trans hp.2⟩, h3⟩
    rw [e2, integral_const_mul, setIntegral_indicator measurableSet_Iio, hset, ← integral_lam_exp,
      intervalIntegral.integral_of_le hp.1.le, integral_Ioc_eq_integral_Ioo]
  have hcp : Continuous fun q => ∫ p in q..t, Fp p := by
    have hc1 := intervalIntegral.continuous_primitive hFi s
    have e : (fun q => ∫ p in q..t, Fp p) = fun q => (∫ p in s..t, Fp p) - ∫ p in s..q, Fp p := by
      funext q; rw [intervalIntegral.integral_interval_sub_left (hFi s t) (hFi s q)]
    rw [e]; exact continuous_const.sub hc1
  have i1 : IntervalIntegrable (fun q => lam * Real.exp (lam * q) * (Real.exp (-lam * t) * u t))
      volume s t := (by fun_prop : Continuous fun q =>
        lam * Real.exp (lam * q) * (Real.exp (-lam * t) * u t)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun q => lam * Real.exp (lam * q) * ∫ p in q..t, Fp p) volume s t :=
    ((by fun_prop : Continuous fun q => lam * Real.exp (lam * q)).mul hcp).intervalIntegrable _ _
  have hlu : ∫ q in s..t, lam * u q = (Real.exp (lam * t) - Real.exp (lam * s)) *
      (Real.exp (-lam * t) * u t) + ∫ p in s..t, Fp p * (Real.exp (lam * p) - Real.exp (lam * s)) := by
    rw [intervalIntegral.integral_congr hA, intervalIntegral.integral_add i1 i2, hC,
      intervalIntegral.integral_mul_const, integral_lam_exp]
  have hFg : ∫ p in s..t, Fp p * (Real.exp (lam * p) - Real.exp (lam * s)) =
      (∫ p in s..t, g p) - Real.exp (lam * s) * ∫ p in s..t, Fp p := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hgi s t)
      ((hFi s t).const_mul _)]
    refine intervalIntegral.integral_congr fun p _ => ?_
    simp only [hFp]
    have : Real.exp (-lam * p) * Real.exp (lam * p) = 1 := by
      rw [← Real.exp_add, show -lam * p + lam * p = 0 by ring, Real.exp_zero]
    calc Real.exp (-lam * p) * g p * (Real.exp (lam * p) - Real.exp (lam * s))
        = (Real.exp (-lam * p) * Real.exp (lam * p)) * g p -
          Real.exp (lam * s) * (Real.exp (-lam * p) * g p) := by ring
      _ = _ := by rw [this, one_mul]
  have hWst := hW s t hst
  have ex1 : Real.exp (lam * t) * Real.exp (-lam * t) = 1 := by
    rw [← Real.exp_add, show lam * t + -lam * t = 0 by ring, Real.exp_zero]
  have ex2 : Real.exp (lam * s) * Real.exp (-lam * s) = 1 := by
    rw [← Real.exp_add, show lam * s + -lam * s = 0 by ring, Real.exp_zero]
  have hui : IntervalIntegrable (fun q => lam * u q) volume s t :=
    (continuous_const.mul hu).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hui (hgi s t), hlu, hFg, ← hWst]
  have e3 : (Real.exp (lam * t) - Real.exp (lam * s)) * (Real.exp (-lam * t) * u t) =
      (Real.exp (lam * t) * Real.exp (-lam * t)) * u t -
        Real.exp (lam * s) * (Real.exp (-lam * t) * u t) := by ring
  have e4 : Real.exp (lam * s) * (Real.exp (-lam * s) * u s - Real.exp (-lam * t) * u t) =
      (Real.exp (lam * s) * Real.exp (-lam * s)) * u s -
        Real.exp (lam * s) * (Real.exp (-lam * t) * u t) := by ring
  rw [e3, e4, ex1, ex2]
  ring
end EthierKurtz.AN
end
section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ContDiff
namespace EthierKurtz.AN
set_option synthInstance.maxHeartbeats 400000
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {c M : ℝ} {a₀ : ℝ → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
section
variable (ha : GoodCoef c M a₀) (hc : 0 ≤ c) {lam : ℝ} (hlam : 0 < lam)
  {h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
  (h1 : ContDiff ℝ ∞ h) (h2 : HasCompactSupport h) (x : EuclideanSpace ℝ (Fin d))
include ha hc hlam h1 h2
lemma fderiv2_U (r : ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => U a₀ lam h r y)) x = U a₀ lam (Dy (Dy h)) r x := by
  rw [fderiv_U ha hc hlam h1 h2 r, fderiv_U ha hc hlam (Dy_scs h1 h2).1 (Dy_scs h1 h2).2 r]
lemma V_cont : Continuous fun q => U a₀ lam (Dy (Dy h)) q x := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  have h3 : Continuous fun q : ℝ => (q, x) := continuous_id.prodMk continuous_const
  have h4 := (U_cont ha hc hH hlam).comp h3
  exact h4
lemma g_meas : Measurable fun q => h (q, x) + genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x) :=
  (h1.continuous.comp (continuous_id.prodMk continuous_const)).measurable.add
    (measurable_genF ha.1 (V_cont ha hc hlam h1 h2 x).measurable)
lemma g_bdd : ∃ C, ∀ q, |h (q, x) + genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)| ≤ C := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  obtain ⟨L₂, S₂, hH₂⟩ := scs_lipbdd (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).1
    (Dy_scs (Dy_scs h1 h2).1 (Dy_scs h1 h2).2).2
  refine ⟨S + (1 / 2) * (d : ℝ) ^ 2 * (M * ∫ τ in Set.Ioi (0:ℝ), Real.exp (-lam * τ) * S₂),
    fun q => ?_⟩
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]; exact hH.2.2 _
  · refine (genF_abs_le _ _).trans ?_
    have hM : 0 ≤ M := (norm_nonneg _).trans (ha.2.2.2 0)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha.2.2.2 q) (U_norm_le ha hc hH₂ hlam q x)
      (norm_nonneg (U a₀ lam (Dy (Dy h)) q x)) hM) (by positivity)
lemma W_identity {s t : ℝ} (hst : s ≤ t) :
    Real.exp (-lam * s) * U a₀ lam h s x - Real.exp (-lam * t) * U a₀ lam h t x =
      ∫ q in s..t, Real.exp (-lam * q) *
        (h (q, x) + genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)) := by
  rw [W_eq ha hc hlam h1 h2 x s, W_eq ha hc hlam h1 h2 x t, Wdiff1 ha hc hlam h1 h2 x hst,
    Wdiff2 ha hc hlam h1 h2 x hst]
  obtain ⟨C, hC⟩ := g_bdd ha hc hlam h1 h2 x
  have i1 : IntervalIntegrable (fun q => Real.exp (-lam * q) * h (q, x)) volume s t :=
    ((by fun_prop : Continuous fun q : ℝ => Real.exp (-lam * q)).mul
      (h1.continuous.comp (continuous_id.prodMk continuous_const))).intervalIntegrable _ _
  have i2 : IntervalIntegrable
      (fun q => Real.exp (-lam * q) * genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)) volume s t := by
    have hm := measurable_genF ha.1 (V_cont ha hc hlam h1 h2 x).measurable
    have hb : ∀ q, |genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)| ≤
        |h (q, x) + genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)| + |h (q, x)| := by
      intro q
      calc _ = |(h (q, x) + genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)) + -h (q, x)| := by ring_nf
        _ ≤ _ := by rw [← abs_neg (h (q, x))]; exact abs_add_le _ _
    obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
    have hgi : IntervalIntegrable (fun q => genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)) volume s t :=
      (intervalIntegrable_const (c := C + S)).mono_fun hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q => by
          show ‖genF (a₀ q) (U a₀ lam (Dy (Dy h)) q x)‖ ≤ ‖C + S‖
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          refine (hb q).trans ?_
          have h5 : |h (q, x)| ≤ S := by rw [← Real.norm_eq_abs]; exact hH.2.2 _
          have h6 := hC q
          have h7 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
          have h8 : 0 ≤ S := (abs_nonneg _).trans h5
          rw [abs_of_nonneg (by linarith : 0 ≤ C + S)]; linarith)
    exact hgi.continuousOn_mul
      (by fun_prop : Continuous fun q : ℝ => Real.exp (-lam * q)).continuousOn
  rw [add_comm, ← intervalIntegral.integral_add i1 i2]
  congr 1; funext q; ring
theorem pde_identity {s t : ℝ} (hst : s ≤ t) :
    U a₀ lam h t x - U a₀ lam h s x = ∫ r in s..t,
      (lam * U a₀ lam h r x - diffusionOperator (fun _ => a₀ r) (fun _ => 0)
        (fun y => U a₀ lam h r y) x - h (r, x)) := by
  obtain ⟨L, S, hH⟩ := scs_lipbdd h1 h2
  obtain ⟨C, hC⟩ := g_bdd ha hc hlam h1 h2 x
  have hu : Continuous fun q => U a₀ lam h q x := by
    have h3 : Continuous fun q : ℝ => (q, x) := continuous_id.prodMk continuous_const
    have h4 := (U_cont ha hc hH hlam).comp h3
    exact h4
  rw [exp_transfer hu (g_meas ha hc hlam h1 h2 x) hC
    (fun s t hst => W_identity ha hc hlam h1 h2 x hst) hst]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y => U a₀ lam h r y)) x := by
    have := U_contDiff_top ha hc hlam h h1 h2 r
    exact ((contDiff_infty_iff_fderiv.1 this).2.differentiable (by simp)) x
  rw [diffOp_eq hdiff, fderiv2_U ha hc hlam h1 h2 x r]
  ring
end
end EthierKurtz.AN
end


