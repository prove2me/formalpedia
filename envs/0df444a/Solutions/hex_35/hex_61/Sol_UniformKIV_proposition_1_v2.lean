-- Prove2me | solution 1 for UniformKIV.proposition_1_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:41:56.19239+00:00
-- url     : https://prove2.me/submissions/b46fe42b-37a6-4771-a37e-473973605db3

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model

open scoped InnerProductSpace
open MeasureTheory

namespace UniformKIV.P1

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma isUnit_add_smul (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {c : ℝ} (hc : 0 < c) :
    IsUnit (A + c • (1 : E →L[ℝ] E)) := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := c.toNNReal)
    (Real.toNNReal_pos.2 hc) ?_
  intro x
  have h1 : ⟪(A + c • (1 : E →L[ℝ] E)) x, x⟫_ℝ = ⟪A x, x⟫_ℝ + c * ‖x‖ ^ 2 := by
    simp [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq]
  rw [h1, Real.norm_eq_abs, abs_of_nonneg (by have := hpos x; positivity)]
  rw [Real.coe_toNNReal _ hc.le]
  nlinarith [hpos x]

lemma inverse_apply_cancel {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  have : A * Ring.inverse A = 1 := Ring.mul_inverse_cancel A hu
  simpa using congrArg (fun F : E →L[ℝ] E => F x) this

lemma inverse_apply_of_eq {A : E →L[ℝ] E} (hu : IsUnit A) {x y : E} (h : A y = x) :
    Ring.inverse A x = y := by
  have : Ring.inverse A * A = 1 := Ring.inverse_mul_cancel A hu
  have := congrArg (fun F : E →L[ℝ] E => F y) this
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
  rw [← h]; exact this

/-- Cauchy–Schwarz for a positive symmetric operator. -/
lemma cs_pos (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (x y : E) :
    ⟪A x, y⟫_ℝ ^ 2 ≤ ⟪A x, x⟫_ℝ * ⟪A y, y⟫_ℝ := by
  have key : ∀ t : ℝ, 0 ≤ ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
    intro t
    have := hpos (x + t • y)
    have e : ⟪A (x + t • y), x + t • y⟫_ℝ
        = ⟪A x, x⟫_ℝ + 2 * t * ⟪A x, y⟫_ℝ + t ^ 2 * ⟪A y, y⟫_ℝ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real]
      rw [hsym y x, real_inner_comm (A x) y]
      ring
    linarith
  set a := ⟪A x, x⟫_ℝ
  set b := ⟪A x, y⟫_ℝ
  set c := ⟪A y, y⟫_ℝ
  have ha : 0 ≤ a := hpos x
  have hc : 0 ≤ c := hpos y
  by_cases hc0 : c = 0
  · have hb : b = 0 := by
      by_contra hb
      have h1 := key (-(a + 1) / (2 * b))
      have h2 : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      rw [hc0, h2] at h1
      linarith
    rw [hb, hc0]; simp
  · have hcp : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := key (-b / c)
    have h2 : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp; ring
    rw [h2] at h1
    have h3 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hcp] at h3
    linarith

end General


section Outer

variable {Ω : Type*} [MeasurableSpace Ω] {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma outer_apply (x : F) (y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x : F) (y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : F × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma integrable_outer (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → F} {g : Ω → E}
    (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P) {a b : ℝ}
    (hfa : ∀ᵐ o ∂P, ‖f o‖ ≤ a) (hgb : ∀ᵐ o ∂P, ‖g o‖ ≤ b) :
    Integrable (fun o => outer (f o) (g o)) P := by
  have hm : AEStronglyMeasurable (fun o => outer (f o) (g o)) P :=
    continuous_outer.comp_aestronglyMeasurable (hf.prodMk hg)
  refine Integrable.of_bound (C := a * b) hm ?_
  filter_upwards [hfa, hgb] with o h1 h2
  refine (norm_outer_le _ _).trans ?_
  exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

lemma inner_integral_outer (P : Measure Ω) {f : Ω → F} {g : Ω → E}
    (hint : Integrable (fun o => outer (f o) (g o)) P) (y : F) (x : E) :
    ⟪y, (∫ o, outer (f o) (g o) ∂P) x⟫_ℝ = ∫ o, ⟪y, f o⟫_ℝ * ⟪g o, x⟫_ℝ ∂P := by
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun o => outer (f o) (g o) x) P :=
    (ContinuousLinearMap.apply ℝ F x).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; ext o
  rw [outer_apply, inner_smul_right, mul_comm]

end Outer


section Model

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]

omit [CompleteSpace Hx] [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [CompleteSpace Hz] [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma zSigma_le : zSigma (𝒵 := 𝒵) (𝒳 := 𝒳) ≤ (inferInstance : MeasurableSpace (𝒵 × 𝒳 × ℝ)) :=
  measurable_fst.comap_le

lemma integral_mul_condExp {P : Measure (𝒵 × 𝒳 × ℝ)} [IsFiniteMeasure P]
    {φ f : 𝒵 × 𝒳 × ℝ → ℝ} (hφ : StronglyMeasurable[zSigma] φ)
    (hφf : Integrable (φ * f) P) (hf : Integrable f P) :
    ∫ o, φ o * f o ∂P = ∫ o, φ o * (P[f | zSigma]) o ∂P := by
  have h1 := integral_condExp (μ := P) (f := φ * f) (zSigma_le (𝒳 := 𝒳) (𝒵 := 𝒵))
  rw [← show (∫ o, (φ * f) o ∂P) = ∫ o, φ o * f o ∂P from rfl, ← h1]
  refine integral_congr_ae ?_
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hφ hφf hf] with o ho
  simpa using ho

variable (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma psi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P :=
  (hM.2.1.comp (measurable_fst.comp measurable_snd)).stronglyMeasurable.aestronglyMeasurable

lemma phi_aesm (hM : Standing M κx κz σbar) :
    AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => M.ϕ o.1) M.P :=
  (hM.2.2.1.comp measurable_fst).stronglyMeasurable.aestronglyMeasurable

lemma psi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ψ o.2.1‖ ≤ κx :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.1 _

lemma phi_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖M.ϕ o.1‖ ≤ κz :=
  Filter.Eventually.of_forall fun o => hM.2.2.2.2.2.2.2.1 _

lemma cme_aesm : AEStronglyMeasurable (cme M) M.P :=
  ((stronglyMeasurable_condExp (m := zSigma) (μ := M.P)
    (f := fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1)).mono (zSigma_le (𝒳 := 𝒳) (𝒵 := 𝒵))).aestronglyMeasurable

lemma cme_bdd (hM : Standing M κx κz σbar) : ∀ᵐ o ∂M.P, ‖cme M o‖ ≤ κx :=
  ae_bdd_norm_condExp_of_ae_bdd_norm (psi_bdd M hM)

lemma inner_Sz (hM : Standing M κx κz σbar) (a b : Hz) :
    ⟪a, Sz M b⟫_ℝ = ∫ o, ⟪a, M.ϕ o.1⟫_ℝ * ⟪M.ϕ o.1, b⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (phi_aesm M hM)
    (phi_bdd M hM) (phi_bdd M hM)) a b

lemma inner_S (hM : Standing M κx κz σbar) (g : Hz) (x : Hx) :
    ⟪g, S M x⟫_ℝ = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (phi_aesm M hM) (psi_aesm M hM)
    (phi_bdd M hM) (psi_bdd M hM)) g x

lemma inner_T (hM : Standing M κx κz σbar) (w x : Hx) :
    ⟪w, T M x⟫_ℝ = ∫ o, ⟪w, cme M o⟫_ℝ * ⟪cme M o, x⟫_ℝ ∂M.P := by
  have := hM.1
  exact inner_integral_outer M.P (integrable_outer M.P (cme_aesm M) (cme_aesm M)
    (cme_bdd M hM) (cme_bdd M hM)) w x

lemma integrable_psi (hM : Standing M κx κz σbar) :
    Integrable (fun o : 𝒵 × 𝒳 × ℝ => M.ψ o.2.1) M.P := by
  have := hM.1
  exact Integrable.of_bound (psi_aesm M hM) κx (psi_bdd M hM)

lemma inner_cme (hM : Standing M κx κz σbar) (f : Hx) :
    (fun o => ⟪f, cme M o⟫_ℝ) =ᵐ[M.P]
      M.P[fun o => ⟪f, M.ψ o.2.1⟫_ℝ | zSigma] := by
  have := (innerSL ℝ f).comp_condExp_comm (m := zSigma) (integrable_psi M hM)
  simpa [Function.comp_def, cme] using this


lemma T_eq_Sz (hM : Standing M κx κz σbar) {w x : Hx} {uw ux : Hz}
    (hw : M.P[fun o => ⟪w, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪uw, M.ϕ o.1⟫_ℝ)
    (hx : M.P[fun o => ⟪x, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪ux, M.ϕ o.1⟫_ℝ) :
    ⟪w, T M x⟫_ℝ = ⟪uw, Sz M ux⟫_ℝ := by
  rw [inner_T M hM, inner_Sz M hM]
  refine integral_congr_ae ?_
  filter_upwards [(inner_cme M hM w).trans hw, (inner_cme M hM x).trans hx] with o h1 h2
  rw [real_inner_comm x (cme M o), real_inner_comm ux (M.ϕ o.1)]
  rw [h1, h2]

lemma S_eq_Sz (hM : Standing M κx κz σbar) {x : Hx} {ux : Hz}
    (hx : M.P[fun o => ⟪x, M.ψ o.2.1⟫_ℝ | zSigma] =ᵐ[M.P] fun o => ⟪ux, M.ϕ o.1⟫_ℝ) :
    S M x = Sz M ux := by
  have := hM.1
  refine ext_inner_left ℝ fun g => ?_
  rw [inner_S M hM, inner_Sz M hM]
  have hφm : Measurable fun z : 𝒵 => ⟪g, M.ϕ z⟫_ℝ := (measurable_const.inner hM.2.2.1)
  have hφ : StronglyMeasurable[zSigma] (fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) :=
    (hφm.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hfm : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P :=
    ((measurable_const.inner hM.2.1).comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
  have hφm' : AEStronglyMeasurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) M.P :=
    (hφm.comp measurable_fst).aestronglyMeasurable
  have hf : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P := by
    refine Integrable.of_bound hfm (‖x‖ * κx) (Filter.Eventually.of_forall fun o => ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hφf : Integrable ((fun o : 𝒵 × 𝒳 × ℝ => ⟪g, M.ϕ o.1⟫_ℝ) *
      fun o : 𝒵 × 𝒳 × ℝ => ⟪x, M.ψ o.2.1⟫_ℝ) M.P := by
    refine Integrable.of_bound (hφm'.mul hfm) (‖g‖ * κz * (‖x‖ * κx))
      (Filter.Eventually.of_forall fun o => ?_)
    simp only [Pi.mul_apply, norm_mul]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by have := hM.2.2.2.2.1; positivity)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
  have e1 : ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, x⟫_ℝ ∂M.P
      = ∫ o, ⟪g, M.ϕ o.1⟫_ℝ * ⟪x, M.ψ o.2.1⟫_ℝ ∂M.P := by
    congr 1; ext o; rw [real_inner_comm x (M.ψ o.2.1)]
  rw [e1, integral_mul_condExp hφ hφf hf]
  refine integral_congr_ae ?_
  filter_upwards [hx] with o ho
  rw [ho, real_inner_comm ux]

end Model


section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ι : Type*} (A : E →L[ℝ] E) (b : HilbertBasis ι ℝ E)

lemma coef_apply (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hb : ∀ i, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i) (i : ι) (v : E) :
    ⟪b i, A v⟫_ℝ = ⟪b i, A (b i)⟫_ℝ * ⟪b i, v⟫_ℝ := by
  calc ⟪b i, A v⟫_ℝ = ⟪A (b i), v⟫_ℝ := (hsym _ _).symm
    _ = ⟪⟪b i, A (b i)⟫_ℝ • b i, v⟫_ℝ := by rw [← hb i]
    _ = _ := real_inner_smul_left _ _ _

lemma eig_nonneg (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) (i : ι) : 0 ≤ ⟪b i, A (b i)⟫_ℝ := by
  rw [real_inner_comm]; exact hpos _

lemma coef_inverse (hsym : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ)
    (hb : ∀ i, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i) {c : ℝ} (hc : 0 < c) (i : ι) (v : E) :
    ⟪b i, Ring.inverse (A + c • (1 : E →L[ℝ] E)) v⟫_ℝ
      = (⟪b i, A (b i)⟫_ℝ + c)⁻¹ * ⟪b i, v⟫_ℝ := by
  have hu := isUnit_add_smul A hpos hc
  set y := Ring.inverse (A + c • (1 : E →L[ℝ] E)) v
  have hy := inverse_apply_cancel hu v
  have h1 : ⟪b i, v⟫_ℝ = (⟪b i, A (b i)⟫_ℝ + c) * ⟪b i, y⟫_ℝ := by
    conv_lhs => rw [← hy]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
    rw [coef_apply A b hsym hb]; ring
  have hpos' : 0 < ⟪b i, A (b i)⟫_ℝ + c := by have := eig_nonneg A b hpos i; linarith
  rw [h1]; field_simp

omit [CompleteSpace E] in
lemma eig_le_norm (i : ι) : ⟪b i, A (b i)⟫_ℝ ≤ ‖A‖ := by
  have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
  calc ⟪b i, A (b i)⟫_ℝ ≤ ‖b i‖ * ‖A (b i)‖ := real_inner_le_norm _ _
    _ ≤ ‖b i‖ * (‖A‖ * ‖b i‖) := by gcongr; exact A.le_opNorm _
    _ = ‖A‖ := by rw [h1]; ring

/-- Coefficients of a diagonal series with bounded multipliers. -/
lemma coef_tsum (m : ι → ℝ) (K : ℝ) (hm : ∀ i, |m i| ≤ K) (x : E) (j : ι) :
    ⟪b j, ∑' i, (m i * ⟪b i, x⟫_ℝ) • b i⟫_ℝ = m j * ⟪b j, x⟫_ℝ := by
  have hmem : Memℓp (fun i => m i * ⟪b i, x⟫_ℝ) 2 := by
    have h0 : Memℓp (fun i => K * ⟪b i, x⟫_ℝ) 2 := by
      have := (lp.memℓp (b.repr x)).const_mul K
      simpa [b.repr_apply_apply] using this
    refine h0.mono' fun i => ?_
    simp only [norm_mul, Real.norm_eq_abs]
    have hK : 0 ≤ K := (abs_nonneg _).trans (hm i)
    rw [abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)
  let f : lp (fun _ : ι => ℝ) 2 := ⟨_, hmem⟩
  have hs := b.hasSum_repr_symm f
  rw [hs.tsum_eq, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Parseval in an orthonormal Hilbert basis. -/
lemma hasSum_sq (v : E) : HasSum (fun i => ⟪b i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at this
  have e : (fun i => ⟪b i, v⟫_ℝ ^ 2) = fun i => ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
    funext i; rw [real_inner_comm (b i) v, sq]
  rw [e]; exact this

end Spectral

lemma rpow_coef {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (hpos : ∀ x, 0 ≤ ⟪A x, x⟫_ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∃ (s : Set E) (b : HilbertBasis s ℝ E), ∀ i : s, A (b i) = ⟪b i, A (b i)⟫_ℝ • b i)
    (j : h.choose) (x : E) :
    ⟪h.choose_spec.choose j, rpowApply A γ x⟫_ℝ
      = ⟪h.choose_spec.choose j, A (h.choose_spec.choose j)⟫_ℝ ^ γ
        * ⟪h.choose_spec.choose j, x⟫_ℝ := by
  unfold rpowApply
  rw [dif_pos h]
  set b := h.choose_spec.choose
  refine coef_tsum b (fun i => ⟪b i, A (b i)⟫_ℝ ^ γ) (‖A‖ ^ γ) (fun i => ?_) x j
  have h0 := eig_nonneg A b hpos i
  rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
  exact Real.rpow_le_rpow h0 (eig_le_norm A b i) hγ


section Scalar

lemma specConst_nonneg {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : 0 ≤ specConst ν := by
  unfold specConst
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h0 _)

lemma specConst_le_one {ν : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) : specConst ν ≤ 1 := by
  unfold specConst
  have := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ν) (w₂ := ν) (p₁ := 1 - ν) (p₂ := ν)
    (by linarith) h0 (by linarith) h0 (by ring)
  nlinarith

lemma spec_bound {ν γ t : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hγ : 0 < γ) (ht : 0 ≤ t) :
    γ * t ^ ν ≤ specConst ν * γ ^ ν * (t + γ) := by
  rcases h0.lt_or_eq with h0 | h0
  · rcases h1.lt_or_eq with h1 | h1
    · have hw : 0 < 1 - ν := by linarith
      have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - ν) (w₂ := ν)
        (p₁ := γ / (1 - ν)) (p₂ := t / ν) hw.le h0.le (by positivity) (by positivity) (by ring)
      have e1 : (1 - ν) * (γ / (1 - ν)) + ν * (t / ν) = γ + t := by field_simp
      rw [e1, Real.div_rpow hγ.le hw.le, Real.div_rpow ht h0.le] at amgm
      have hA : 0 < (1 - ν) ^ (1 - ν) := Real.rpow_pos_of_pos hw _
      have hB : 0 < ν ^ ν := Real.rpow_pos_of_pos h0 _
      have amgm' : γ ^ (1 - ν) * t ^ ν ≤ specConst ν * (γ + t) := by
        unfold specConst
        rw [div_mul_div_comm, div_le_iff₀ (by positivity)] at amgm
        linarith
      have e2 : γ * t ^ ν = γ ^ ν * (γ ^ (1 - ν) * t ^ ν) := by
        rw [← mul_assoc, ← Real.rpow_add hγ]; simp
      rw [e2]
      have := mul_le_mul_of_nonneg_left amgm' (Real.rpow_nonneg hγ.le ν)
      nlinarith
    · subst h1
      simp [specConst]
      nlinarith
  · subst h0
    simp [specConst]
    linarith

lemma rpow_half_add_sq {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 < β) :
    (s ^ (1 / 2 + β)) ^ 2 = s * (s ^ β) ^ 2 := by
  have e1 : (s ^ (1 / 2 + β)) ^ 2 = s ^ ((1 / 2 + β) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
  have e2 : (s ^ β) ^ 2 = s ^ (β * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs]; norm_num
  rw [e1, e2, show (1 / 2 + β) * 2 = 1 + β * 2 by ring,
    Real.rpow_add' hs (by linarith), Real.rpow_one]

end Scalar


section Ops

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ} (hM : Standing M κx κz σbar)
include hM

lemma Sz_sym (a b : Hz) : ⟪Sz M a, b⟫_ℝ = ⟪a, Sz M b⟫_ℝ := by
  rw [real_inner_comm, inner_Sz M hM, inner_Sz M hM]
  congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

lemma Sz_pos (a : Hz) : 0 ≤ ⟪Sz M a, a⟫_ℝ := by
  rw [Sz_sym M hM, inner_Sz M hM]
  refine integral_nonneg fun o => ?_
  simp only [Pi.zero_apply]
  rw [real_inner_comm (M.ϕ o.1) a]; exact mul_self_nonneg _

lemma T_sym (a b : Hx) : ⟪T M a, b⟫_ℝ = ⟪a, T M b⟫_ℝ := by
  rw [real_inner_comm, inner_T M hM, inner_T M hM]
  congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

lemma T_pos (a : Hx) : 0 ≤ ⟪T M a, a⟫_ℝ := by
  rw [T_sym M hM, inner_T M hM]
  refine integral_nonneg fun o => ?_
  simp only [Pi.zero_apply]
  rw [real_inner_comm (cme M o) a]; exact mul_self_nonneg _

variable {μ : ℝ} (hμ : 0 < μ)
include hμ

lemma Rz_unit : IsUnit (Sz M + μ • (1 : Hz →L[ℝ] Hz)) := isUnit_add_smul _ (Sz_pos M hM) hμ

lemma Sz_Rz (a : Hz) : Sz M (Rz M μ a) = a - μ • Rz M μ a := by
  have h := inverse_apply_cancel (Rz_unit M hM hμ) a
  rw [eq_sub_iff_add_eq]
  simpa [Rz] using h

lemma Rz_Sz (a : Hz) : Rz M μ (Sz M a) = a - μ • Rz M μ a := by
  have hu := Rz_unit M hM hμ
  unfold Rz
  refine inverse_apply_of_eq hu ?_
  have h := inverse_apply_cancel hu a
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, map_sub, map_smul] at h ⊢
  rw [h]; abel

lemma Rz_sym (a b : Hz) : ⟪Rz M μ a, b⟫_ℝ = ⟪a, Rz M μ b⟫_ℝ := by
  have hu := Rz_unit M hM hμ
  have ha := inverse_apply_cancel hu a
  have hb := inverse_apply_cancel hu b
  unfold Rz
  set a' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) a
  set b' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [Sz_sym M hM]

lemma Rz_pos (a : Hz) : 0 ≤ ⟪Rz M μ a, a⟫_ℝ := by
  have hu := Rz_unit M hM hμ
  have ha := inverse_apply_cancel hu a
  unfold Rz
  set a' := Ring.inverse (Sz M + μ • (1 : Hz →L[ℝ] Hz)) a
  conv_rhs => rw [← ha]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_add_right, inner_smul_right]
  have h1 := Sz_pos M hM a'
  rw [real_inner_comm] at h1
  have h2 : 0 ≤ ⟪a', a'⟫_ℝ := real_inner_self_nonneg
  positivity


lemma Tmu_inner (w x : Hx) : ⟪w, Tmu M μ x⟫_ℝ = ⟪S M w, Rz M μ (S M x)⟫_ℝ := by
  unfold Tmu Sstar
  simp [ContinuousLinearMap.adjoint_inner_right]

lemma Tmu_sym (a b : Hx) : ⟪Tmu M μ a, b⟫_ℝ = ⟪a, Tmu M μ b⟫_ℝ := by
  rw [real_inner_comm, Tmu_inner M hM hμ, Tmu_inner M hM hμ, ← Rz_sym M hM hμ, real_inner_comm]

lemma Tmu_pos (a : Hx) : 0 ≤ ⟪Tmu M μ a, a⟫_ℝ := by
  rw [real_inner_comm, Tmu_inner M hM hμ, real_inner_comm]
  exact Rz_pos M hM hμ _

/-- The projected link bound: `μ² ⟪S_z R u, R u⟫ ≤ (C_β r μ^β ‖x‖)²` when `S x = S_z u`. -/
lemma proj_bound {β r : ℝ} (hA2 : LinkCond M β r) {x : Hx} {u : Hz} (hSx : S M x = Sz M u) :
    μ ^ 2 * ⟪Sz M (Rz M μ u), Rz M μ u⟫_ℝ ≤ (specConst β * r * μ ^ β * ‖x‖) ^ 2 := by
  obtain ⟨hβ1, hβ2, hr, hlink⟩ := hA2
  set R := Rz M μ
  set a2 := μ ^ 2 * ⟪Sz M (R u), R u⟫_ℝ
  have ha2 : 0 ≤ a2 := mul_nonneg (sq_nonneg _) (Sz_pos M hM _)
  -- a2 = μ² ⟪S x, R (R u)⟫
  have e1 : ⟪Sz M (R u), R u⟫_ℝ = ⟪S M x, R (R u)⟫_ℝ := by
    rw [hSx, Sz_Rz M hM hμ]
    rw [show ⟪Sz M u, R (R u)⟫_ℝ = ⟪R (Sz M u), R u⟫_ℝ from (Rz_sym M hM hμ _ _).symm,
      Rz_Sz M hM hμ]
  set N := μ ^ 2 * ‖rpowApply (Sz M) (1 / 2 + β) (R (R u))‖
  have hN : 0 ≤ N := by positivity
  have hlinkg := hlink x (R (R u))
  have h1 : a2 ≤ r * ‖x‖ * N := by
    have : a2 = μ ^ 2 * ⟪S M x, R (R u)⟫_ℝ := by rw [← e1]
    rw [this]
    calc μ ^ 2 * ⟪S M x, R (R u)⟫_ℝ ≤ μ ^ 2 * |⟪S M x, R (R u)⟫_ℝ| := by
          gcongr; exact le_abs_self _
      _ ≤ μ ^ 2 * (r * ‖x‖ * ‖rpowApply (Sz M) (1 / 2 + β) (R (R u))‖) := by gcongr
      _ = r * ‖x‖ * N := by ring
  -- spectral comparison: N² ≤ (C_β μ^β)² a2
  have hC0 := specConst_nonneg (show (0:ℝ) ≤ β by linarith) hβ2
  have h2 : N ^ 2 ≤ (specConst β * μ ^ β) ^ 2 * a2 := by
    by_cases hbasis : ∃ (s : Set Hz) (b : HilbertBasis s ℝ Hz),
        ∀ i : s, Sz M (b i) = ⟪b i, Sz M (b i)⟫_ℝ • b i
    · set b := hbasis.choose_spec.choose
      have hb : ∀ i, Sz M (b i) = ⟪b i, Sz M (b i)⟫_ℝ • b i := hbasis.choose_spec.choose_spec
      have hsym := Sz_sym M hM
      have hpos := Sz_pos M hM
      set sv : hbasis.choose → ℝ := fun i => ⟪b i, Sz M (b i)⟫_ℝ
      have hs0 : ∀ i, 0 ≤ sv i := fun i => eig_nonneg _ b hpos i
      have cR : ∀ i v, ⟪b i, R v⟫_ℝ = (sv i + μ)⁻¹ * ⟪b i, v⟫_ℝ := fun i v =>
        coef_inverse _ b hsym hpos hb hμ i v
      have cS : ∀ i v, ⟪b i, Sz M v⟫_ℝ = sv i * ⟪b i, v⟫_ℝ := fun i v =>
        coef_apply _ b hsym hb i v
      have cP : ∀ i v, ⟪b i, rpowApply (Sz M) (1 / 2 + β) v⟫_ℝ
          = sv i ^ (1 / 2 + β) * ⟪b i, v⟫_ℝ := fun i v =>
        rpow_coef (Sz M) hpos (by linarith) hbasis i v
      -- HasSum for N²
      have hsN := hasSum_sq b (rpowApply (Sz M) (1 / 2 + β) (R (R u)))
      have hsA := b.hasSum_inner_mul_inner (R u) (Sz M (R u))
      have hsN' := hsN.mul_left (μ ^ 4)
      have hsA' := hsA.mul_left ((specConst β * μ ^ β) ^ 2 * μ ^ 2)
      have hN2 : N ^ 2 = μ ^ 4 * ‖rpowApply (Sz M) (1 / 2 + β) (R (R u))‖ ^ 2 := by
        simp only [N]; ring
      have hA2' : (specConst β * μ ^ β) ^ 2 * a2
          = (specConst β * μ ^ β) ^ 2 * μ ^ 2 * ⟪R u, Sz M (R u)⟫_ℝ := by
        simp only [a2]; rw [Sz_sym M hM]; ring
      rw [hN2, hA2']
      refine hasSum_le (fun i => ?_) hsN' hsA'
      rw [cP, cR, cR, real_inner_comm (b i) (R u), cS, cR]
      set s := sv i
      set c := ⟪b i, u⟫_ℝ
      set d := (s + μ)⁻¹
      have hd : 0 ≤ d := inv_nonneg.2 (by linarith [hs0 i])
      have hpow : (s ^ (1 / 2 + β)) ^ 2 = s * (s ^ β) ^ 2 :=
        rpow_half_add_sq (hs0 i) (by linarith)
      have hkey : (μ * s ^ β * d) ^ 2 ≤ (specConst β * μ ^ β) ^ 2 := by
        have hb' := spec_bound (show (0:ℝ) ≤ β by linarith) hβ2 hμ (hs0 i)
        have hsd : 0 < s + μ := by linarith [hs0 i]
        have : μ * s ^ β * d ≤ specConst β * μ ^ β := by
          simp only [d]; rw [← div_eq_mul_inv, div_le_iff₀ hsd]; linarith
        have h0 : 0 ≤ μ * s ^ β * d := by
          have := Real.rpow_nonneg (hs0 i) β; positivity
        exact pow_le_pow_left₀ h0 this 2
      have hrest : 0 ≤ μ ^ 2 * s * d ^ 2 * c ^ 2 := by
        have := hs0 i; positivity
      calc μ ^ 4 * (s ^ (1 / 2 + β) * (d * (d * c))) ^ 2
          = (μ * s ^ β * d) ^ 2 * (μ ^ 2 * s * d ^ 2 * c ^ 2) := by
            rw [mul_pow, hpow]; ring
        _ ≤ (specConst β * μ ^ β) ^ 2 * (μ ^ 2 * s * d ^ 2 * c ^ 2) :=
            mul_le_mul_of_nonneg_right hkey hrest
        _ = (specConst β * μ ^ β) ^ 2 * μ ^ 2 * (d * c * (s * (d * c))) := by ring
    · have : rpowApply (Sz M) (1 / 2 + β) (R (R u)) = 0 := by
        unfold rpowApply; rw [dif_neg hbasis]
      have hN0 : N = 0 := by
        show μ ^ 2 * ‖rpowApply (Sz M) (1 / 2 + β) (R (R u))‖ = 0
        rw [this, norm_zero, mul_zero]
      rw [hN0]
      nlinarith [mul_nonneg (sq_nonneg (specConst β * μ ^ β)) ha2]
  -- conclude
  set K := specConst β * r * μ ^ β * ‖x‖
  have hK : 0 ≤ K := by have := Real.rpow_nonneg hμ.le β; positivity
  have h3 : a2 ^ 2 ≤ K ^ 2 * a2 := by
    calc a2 ^ 2 ≤ (r * ‖x‖ * N) ^ 2 := pow_le_pow_left₀ ha2 h1 2
      _ = (r * ‖x‖) ^ 2 * N ^ 2 := by ring
      _ ≤ (r * ‖x‖) ^ 2 * ((specConst β * μ ^ β) ^ 2 * a2) := by gcongr
      _ = K ^ 2 * a2 := by simp only [K]; ring
  rcases ha2.lt_or_eq with hp | hz
  · nlinarith
  · rw [← hz]; positivity


lemma core
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    {β r : ℝ} (hA2 : LinkCond M β r) {lam : ℝ} (hlam : 0 < lam) (x : Hx) :
    ‖Ring.inverse (T M + lam • (1 : Hx →L[ℝ] Hx)) ((T M - Tmu M μ) x)‖
      ≤ specConst β * r * μ ^ β * ‖x‖ / (2 * Real.sqrt lam) := by
  have hB := isUnit_add_smul (T M) (T_pos M hM) hlam
  set y := Ring.inverse (T M + lam • (1 : Hx →L[ℝ] Hx)) ((T M - Tmu M μ) x)
  set w := Ring.inverse (T M + lam • (1 : Hx →L[ℝ] Hx)) y
  have hBa : ∀ v, (T M + lam • (1 : Hx →L[ℝ] Hx)) v = T M v + lam • v := fun v => by simp
  have hy : T M y + lam • y = (T M - Tmu M μ) x := by
    have h := inverse_apply_cancel hB ((T M - Tmu M μ) x); rw [hBa] at h; exact h
  have hw : T M w + lam • w = y := by
    have h := inverse_apply_cancel hB y; rw [hBa] at h; exact h
  obtain ⟨uw, huw⟩ := hWS w
  obtain ⟨ux, hux⟩ := hWS x
  have hSx := S_eq_Sz M hM hux
  have hSw := S_eq_Sz M hM huw
  have e1 : ‖y‖ ^ 2 = ⟪w, (T M - Tmu M μ) x⟫_ℝ := by
    calc ‖y‖ ^ 2 = ⟪y, y⟫_ℝ := (real_inner_self_eq_norm_sq y).symm
      _ = ⟪T M w + lam • w, y⟫_ℝ := by rw [hw]
      _ = ⟪w, T M y + lam • y⟫_ℝ := by
        rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          T_sym M hM]
      _ = ⟪w, (T M - Tmu M μ) x⟫_ℝ := by rw [hy]
  have e2 : ⟪w, (T M - Tmu M μ) x⟫_ℝ = ⟪Sz M uw, μ • Rz M μ ux⟫_ℝ := by
    rw [ContinuousLinearMap.sub_apply, inner_sub_right, T_eq_Sz M hM huw hux, Tmu_inner M hM hμ,
      hSx, hSw, Rz_Sz M hM hμ, inner_sub_right, ← Sz_sym M hM, real_inner_smul_right]
    ring
  have hTw : ⟪Sz M uw, uw⟫_ℝ = ⟪w, T M w⟫_ℝ := by
    rw [Sz_sym M hM, T_eq_Sz M hM huw huw]
  have hwT : ⟪w, T M w⟫_ℝ ≤ ‖y‖ ^ 2 / (4 * lam) := by
    have : ⟪w, T M w⟫_ℝ = ⟪w, y⟫_ℝ - lam * ‖w‖ ^ 2 := by
      rw [← hw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [this, le_div_iff₀ (by positivity)]
    have h1 : ⟪w, y⟫_ℝ ≤ ‖w‖ * ‖y‖ := real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖y‖ - 2 * lam * ‖w‖), norm_nonneg w, norm_nonneg y]
  have hproj := proj_bound M hM hμ hA2 hSx
  set K := specConst β * r * μ ^ β * ‖x‖
  have hK : 0 ≤ K := by
    have := specConst_nonneg (show (0:ℝ) ≤ β by linarith [hA2.1]) hA2.2.1
    have := Real.rpow_nonneg hμ.le β; have := hA2.2.2.1; positivity
  have hcs := cs_pos (Sz M) (Sz_pos M hM) (Sz_sym M hM) uw (μ • Rz M μ ux)
  have hq : ⟪Sz M (μ • Rz M μ ux), μ • Rz M μ ux⟫_ℝ = μ ^ 2 * ⟪Sz M (Rz M μ ux), Rz M μ ux⟫_ℝ := by
    rw [map_smul, inner_smul_left, inner_smul_right]; simp; ring
  have hmain : (‖y‖ ^ 2) ^ 2 ≤ ‖y‖ ^ 2 / (4 * lam) * K ^ 2 := by
    calc (‖y‖ ^ 2) ^ 2 = ⟪Sz M uw, μ • Rz M μ ux⟫_ℝ ^ 2 := by rw [e1, e2]
      _ ≤ ⟪Sz M uw, uw⟫_ℝ * ⟪Sz M (μ • Rz M μ ux), μ • Rz M μ ux⟫_ℝ := hcs
      _ ≤ ‖y‖ ^ 2 / (4 * lam) * K ^ 2 := by
        rw [hTw, hq]
        exact mul_le_mul hwT hproj (mul_nonneg (sq_nonneg _) (Sz_pos M hM _)) (by positivity)
  have hy2 : ‖y‖ ^ 2 ≤ K ^ 2 / (4 * lam) := by
    rcases (sq_nonneg ‖y‖).lt_or_eq with hp | hz
    · have : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 * (K ^ 2 / (4 * lam)) := by
        calc ‖y‖ ^ 2 * ‖y‖ ^ 2 = (‖y‖ ^ 2) ^ 2 := by ring
          _ ≤ ‖y‖ ^ 2 / (4 * lam) * K ^ 2 := hmain
          _ = ‖y‖ ^ 2 * (K ^ 2 / (4 * lam)) := by ring
      exact le_of_mul_le_mul_left this hp
    · rw [← hz]; positivity
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have h4 : (2 * Real.sqrt lam) ^ 2 = 4 * lam := by
    rw [mul_pow, Real.sq_sqrt hlam.le]; norm_num
  have hfin : (K / (2 * Real.sqrt lam)) ^ 2 = K ^ 2 / (4 * lam) := by
    rw [div_pow, h4]
  rw [← hfin] at hy2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hy2


omit hμ in
lemma xB_bound {α : ℝ} {w0 : Hx} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hh0 : M.h0 = rpowApply (T M) α w0) {lam : ℝ} (hlam : 0 < lam) :
    ‖lam • Ring.inverse (T M + lam • (1 : Hx →L[ℝ] Hx)) M.h0‖ ≤ specConst α * lam ^ α * ‖w0‖ := by
  have hC := specConst_nonneg hα0 hα1
  have hRHS : 0 ≤ specConst α * lam ^ α * ‖w0‖ := by
    have := Real.rpow_nonneg hlam.le α; positivity
  by_cases hbasis : ∃ (s : Set Hx) (b : HilbertBasis s ℝ Hx),
      ∀ i : s, T M (b i) = ⟪b i, T M (b i)⟫_ℝ • b i
  · set b := hbasis.choose_spec.choose
    have hb : ∀ i, T M (b i) = ⟪b i, T M (b i)⟫_ℝ • b i := hbasis.choose_spec.choose_spec
    have hsym := T_sym M hM
    have hpos := T_pos M hM
    set tv : hbasis.choose → ℝ := fun i => ⟪b i, T M (b i)⟫_ℝ
    have ht0 : ∀ i, 0 ≤ tv i := fun i => eig_nonneg _ b hpos i
    set xB := lam • Ring.inverse (T M + lam • (1 : Hx →L[ℝ] Hx)) M.h0
    have cx : ∀ i, ⟪b i, xB⟫_ℝ = lam * (tv i + lam)⁻¹ * tv i ^ α * ⟪b i, w0⟫_ℝ := by
      intro i
      simp only [xB]
      rw [real_inner_smul_right, coef_inverse _ b hsym hpos hb hlam, hh0,
        rpow_coef (T M) hpos hα0 hbasis i]
      ring
    have hs1 := hasSum_sq b xB
    have hs2 := (hasSum_sq b w0).mul_left ((specConst α * lam ^ α) ^ 2)
    have hle : ‖xB‖ ^ 2 ≤ (specConst α * lam ^ α) ^ 2 * ‖w0‖ ^ 2 := by
      refine hasSum_le (fun i => ?_) hs1 hs2
      rw [cx]
      have hb' := spec_bound hα0 hα1 hlam (ht0 i)
      have hsd : 0 < tv i + lam := by linarith [ht0 i]
      have h1 : lam * (tv i + lam)⁻¹ * tv i ^ α ≤ specConst α * lam ^ α := by
        rw [mul_comm lam, mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hsd]; linarith
      have h0 : 0 ≤ lam * (tv i + lam)⁻¹ * tv i ^ α := by
        have := Real.rpow_nonneg (ht0 i) α; positivity
      have := pow_le_pow_left₀ h0 h1 2
      calc (lam * (tv i + lam)⁻¹ * tv i ^ α * ⟪b i, w0⟫_ℝ) ^ 2
          = (lam * (tv i + lam)⁻¹ * tv i ^ α) ^ 2 * ⟪b i, w0⟫_ℝ ^ 2 := by ring
        _ ≤ (specConst α * lam ^ α) ^ 2 * ⟪b i, w0⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right this (sq_nonneg _)
    rw [show (specConst α * lam ^ α) ^ 2 * ‖w0‖ ^ 2 = (specConst α * lam ^ α * ‖w0‖) ^ 2 by ring]
      at hle
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hRHS two_ne_zero).1 hle
  · have : M.h0 = 0 := by rw [hh0]; unfold rpowApply; rw [dif_neg hbasis]
    rw [this, map_zero, smul_zero, norm_zero]; exact hRHS

end Ops

end UniformKIV.P1

open UniformKIV UniformKIV.P1

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (α : ℝ) (w0 : Hx) (hA1 : SourceCond M α w0) (β r : ℝ) (hA2 : LinkCond M β r)
    (hWS : ∀ f : Hx, ∃ u : Hz, condExp zSigma M.P (fun o => ⟪f, M.ψ o.2.1⟫_ℝ) =ᵐ[M.P]
      fun o => ⟪u, M.ϕ o.1⟫_ℝ)
    (μ lam : ℝ) (hμ : 0 < μ) (hμlam : μ ≤ lam) (hlam1 : lam ≤ 1)
    (hreg : μ ^ β * r < lam ^ ((1 : ℝ) / 2)) (n : ℕ) :
    Real.sqrt n * ‖hml M μ lam - M.h0‖ ≤
        Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ∧
      Real.sqrt n * ‖h0l M lam - M.h0‖ / (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) ≤
        Real.sqrt n * (specConst α * lam ^ α * ‖w0‖) /
          (1 - specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)) := by
  obtain ⟨hα0, hα1, hh0⟩ := hA1
  obtain ⟨hβ1, hβ2, hr, hlink⟩ := hA2
  have hA2' : LinkCond M β r := ⟨hβ1, hβ2, hr, hlink⟩
  have hlam : 0 < lam := lt_of_lt_of_le hμ hμlam
  have hA := isUnit_add_smul (Tmu M μ) (Tmu_pos M hM hμ) hlam
  have hB := isUnit_add_smul (T M) (T_pos M hM) hlam
  have hAa : ∀ v, (Tmu M μ + lam • (1 : Hx →L[ℝ] Hx)) v = Tmu M μ v + lam • v :=
    fun v => by simp
  have hBa : ∀ v, (T M + lam • (1 : Hx →L[ℝ] Hx)) v = T M v + lam • v := fun v => by simp
  set A := Tmu M μ + lam • (1 : Hx →L[ℝ] Hx)
  set B := T M + lam • (1 : Hx →L[ℝ] Hx)
  set xA := lam • Ring.inverse A M.h0
  set xB := lam • Ring.inverse B M.h0
  have hAxA : A xA = lam • M.h0 := by
    simp only [xA, map_smul, inverse_apply_cancel hA]
  have hml_eq : hml M μ lam - M.h0 = -xA := by
    have : hml M μ lam = M.h0 - xA := by
      unfold hml TmlInv Tml
      refine inverse_apply_of_eq hA ?_
      rw [map_sub, hAxA, hAa]; abel
    rw [this]; abel
  have hBxB : B xB = lam • M.h0 := by
    simp only [xB, map_smul, inverse_apply_cancel hB]
  have h0l_eq : h0l M lam - M.h0 = -xB := by
    have : h0l M lam = M.h0 - xB := by
      unfold h0l
      refine inverse_apply_of_eq hB ?_
      rw [map_sub, hBxB, hBa]; abel
    rw [this]; abel
  -- the resolvent identity
  have hres : xA = xB + Ring.inverse B ((T M - Tmu M μ) xA) := by
    have : Ring.inverse B (lam • M.h0 + (T M - Tmu M μ) xA) = xA := by
      refine inverse_apply_of_eq hB ?_
      rw [hBa, ← hAxA, hAa, ContinuousLinearMap.sub_apply]; abel
    calc xA = Ring.inverse B (lam • M.h0 + (T M - Tmu M μ) xA) := this.symm
      _ = _ := by rw [map_add, map_smul]
  set δ := specConst β * r * μ ^ β / lam ^ ((1 : ℝ) / 2)
  have hsq : lam ^ ((1 : ℝ) / 2) = Real.sqrt lam := (Real.sqrt_eq_rpow lam).symm
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hC1 := specConst_le_one (show (0:ℝ) ≤ β by linarith) hβ2
  have hC0 := specConst_nonneg (show (0:ℝ) ≤ β by linarith) hβ2
  have hμβ : 0 ≤ μ ^ β := Real.rpow_nonneg hμ.le β
  have hδ0 : 0 ≤ δ := by simp only [δ]; rw [hsq]; positivity
  have hδ1 : δ < 1 := by
    simp only [δ]; rw [hsq, div_lt_one hs, ← hsq]
    calc specConst β * r * μ ^ β ≤ 1 * r * μ ^ β := by gcongr
      _ = μ ^ β * r := by ring
      _ < _ := hreg
  have hcore := core M hM hμ hWS hA2' hlam xA
  have hcore' : ‖Ring.inverse B ((T M - Tmu M μ) xA)‖ ≤ δ / 2 * ‖xA‖ := by
    refine hcore.trans (le_of_eq ?_)
    simp only [δ]; rw [hsq]; field_simp
  have hxA : ‖xA‖ ≤ ‖xB‖ / (1 - δ) := by
    rw [le_div_iff₀ (by linarith)]
    have := norm_add_le xB (Ring.inverse B ((T M - Tmu M μ) xA))
    rw [← hres] at this
    nlinarith [norm_nonneg xA]
  have hxB := xB_bound M hM hα0 hα1 hh0 hlam
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  rw [hml_eq, h0l_eq, norm_neg, norm_neg]
  constructor
  · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hxA hsn
  · rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hsn
    exact div_le_div_of_nonneg_right hxB (by linarith)
