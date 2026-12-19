-- Prove2me | solution 1 for UniformKIV.F1_conditional_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:22:20.99784+00:00
-- url     : https://prove2.me/submissions/f0875df5-5db7-4a10-bfaf-ab47db0d1fc5

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates
import Definitions.hex_7e.hex_90.Def_UniformKIV_F1Events
import Theorems.hex_1d.hex_5c.Thm_GaussianMatrix_gaussian_concentration

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.F1L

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

lemma apply_le_of_opNorm {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] (L : E' →L[ℝ] F') {c : ℝ} (hc : ‖L‖ ≤ c)
    (x : E') : ‖L x‖ ≤ c * ‖x‖ :=
  (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))

end General

/-! ## Generic resolvent calculus -/

section Gen

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `(A + μ)^{-1}`. -/
noncomputable def Rg (A : E →L[ℝ] E) (μ : ℝ) : E →L[ℝ] E :=
  Ring.inverse (A + μ • (1 : E →L[ℝ] E))

/-- `A` positive and symmetric. -/
def PosSym (A : E →L[ℝ] E) : Prop :=
  (∀ x, 0 ≤ ⟪A x, x⟫_ℝ) ∧ ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ

/-- `B* (A+μ)^{-1} B`. -/
noncomputable def Tg (A : E →L[ℝ] E) (B : F →L[ℝ] E) (μ : ℝ) : F →L[ℝ] F :=
  ContinuousLinearMap.adjoint B ∘L Rg A μ ∘L B

/-- `(B* (A+μ)^{-1} B + λ)^{-1}`. -/
noncomputable def Tig (A : E →L[ℝ] E) (B : F →L[ℝ] E) (μ lam : ℝ) : F →L[ℝ] F :=
  Ring.inverse (Tg A B μ + lam • (1 : F →L[ℝ] F))

variable {A : E →L[ℝ] E} (hA : PosSym A) {μ : ℝ} (hμ : 0 < μ)
include hA hμ

lemma Rg_unit : IsUnit (A + μ • (1 : E →L[ℝ] E)) := isUnit_add_smul _ hA.1 hμ

lemma Rg_cancel (x : E) : A (Rg A μ x) + μ • Rg A μ x = x := by
  have := inverse_apply_cancel (Rg_unit hA hμ) x
  simpa [Rg] using this

lemma Rg_of_eq {x y : E} (h : A y + μ • y = x) : Rg A μ x = y :=
  inverse_apply_of_eq (Rg_unit hA hμ) (by simpa using h)

lemma Rg_sym (a b : E) : ⟪Rg A μ a, b⟫_ℝ = ⟪a, Rg A μ b⟫_ℝ := by
  have ha := Rg_cancel hA hμ a
  have hb := Rg_cancel hA hμ b
  set a' := Rg A μ a
  set b' := Rg A μ b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [hA.2 a' b']

lemma Rg_inner_eq (y : E) :
    ⟪Rg A μ y, y⟫_ℝ = ⟪A (Rg A μ y), Rg A μ y⟫_ℝ + μ * ‖Rg A μ y‖ ^ 2 := by
  have h := Rg_cancel hA hμ y
  set g := Rg A μ y
  conv_lhs => rw [← h]
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]

lemma Rg_pos (y : E) : 0 ≤ ⟪Rg A μ y, y⟫_ℝ := by
  rw [Rg_inner_eq hA hμ]
  have := hA.1 (Rg A μ y)
  positivity

lemma Rg_norm_sq (y : E) : μ * ‖Rg A μ y‖ ^ 2 ≤ ⟪Rg A μ y, y⟫_ℝ := by
  rw [Rg_inner_eq hA hμ]
  have := hA.1 (Rg A μ y)
  linarith

lemma Rg_norm (y : E) : ‖Rg A μ y‖ ≤ ‖y‖ / μ := by
  have h1 := Rg_norm_sq hA hμ y
  have h2 := real_inner_le_norm (Rg A μ y) y
  rw [le_div_iff₀ hμ]
  set t := ‖Rg A μ y‖
  have ht : 0 ≤ t := norm_nonneg _
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]; exact norm_nonneg _
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    nlinarith

lemma Rg_opNorm : ‖Rg A μ‖ ≤ 1 / μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [one_div_mul_eq_div]; exact Rg_norm hA hμ y

lemma Rg_quad (y : E) : ⟪Rg A μ y, y⟫_ℝ ≤ ‖y‖ ^ 2 / μ := by
  have h1 := real_inner_le_norm (Rg A μ y) y
  have h2 := Rg_norm hA hμ y
  calc ⟪Rg A μ y, y⟫_ℝ ≤ ‖Rg A μ y‖ * ‖y‖ := h1
    _ ≤ ‖y‖ / μ * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖y‖ ^ 2 / μ := by ring

/-- Resolvent identity: `(A'+μ)^{-1} - (A+μ)^{-1} = (A+μ)^{-1}(A - A')(A'+μ)^{-1}`. -/
lemma Rg_sub {A' : E →L[ℝ] E} (hA' : PosSym A') (x : E) :
    Rg A' μ x - Rg A μ x = Rg A μ ((A - A') (Rg A' μ x)) := by
  have h' := Rg_cancel hA' hμ x
  set y := Rg A' μ x
  symm
  apply Rg_of_eq hA hμ
  have hlin : A (Rg A μ x) + μ • Rg A μ x = x := Rg_cancel hA hμ x
  rw [ContinuousLinearMap.sub_apply, map_sub, smul_sub]
  have e : A y - A (Rg A μ x) + (μ • y - μ • Rg A μ x) =
      A y + μ • y - (A (Rg A μ x) + μ • Rg A μ x) := by abel
  rw [e, hlin]
  conv_lhs => rw [← h']
  abel

/-- Bias bound from an AM–GM domination. -/
lemma bias_of_AM {B : F →L[ℝ] E} {κ : ℝ}
    (hAM : ∀ g d, 2 * ⟪B d, g⟫_ℝ ≤ ⟪A g, g⟫_ℝ + κ ^ 2 * ‖d‖ ^ 2) (d : F) :
    ⟪B d, Rg A μ (B d)⟫_ℝ ≤ κ ^ 2 * ‖d‖ ^ 2 := by
  have e := Rg_inner_eq hA hμ (B d)
  have h := hAM (Rg A μ (B d)) d
  rw [real_inner_comm] at e
  have : 0 ≤ μ * ‖Rg A μ (B d)‖ ^ 2 := by positivity
  linarith

lemma Rg_bias {B : F →L[ℝ] E} {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ d, ⟪B d, Rg A μ (B d)⟫_ℝ ≤ κ ^ 2 * ‖d‖ ^ 2) (d : F) :
    ‖Rg A μ (B d)‖ ≤ κ * ‖d‖ / Real.sqrt μ := by
  have h1 := Rg_norm_sq hA hμ (B d)
  have h2 := hb d
  rw [real_inner_comm] at h2
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  rw [le_div_iff₀ hs]
  have hsq : (‖Rg A μ (B d)‖ * Real.sqrt μ) ^ 2 ≤ (κ * ‖d‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ.le]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

lemma Tg_inner (B : F →L[ℝ] E) (w x : F) : ⟪w, Tg A B μ x⟫_ℝ = ⟪B w, Rg A μ (B x)⟫_ℝ := by
  unfold Tg
  simp [ContinuousLinearMap.adjoint_inner_right]

lemma Tg_posSym (B : F →L[ℝ] E) : PosSym (Tg A B μ) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [real_inner_comm, Tg_inner hA hμ, real_inner_comm]; exact Rg_pos hA hμ _
  · rw [real_inner_comm, Tg_inner hA hμ, Tg_inner hA hμ, ← Rg_sym hA hμ, real_inner_comm]

variable {lam : ℝ} (hlam : 0 < lam)
include hlam

lemma Tig_cancel (B : F →L[ℝ] E) (x : F) :
    Tg A B μ (Tig A B μ lam x) + lam • Tig A B μ lam x = x := by
  have := inverse_apply_cancel (isUnit_add_smul _ (Tg_posSym hA hμ B).1 hlam) x
  simpa [Tig] using this

lemma Tig_coercive (B : F →L[ℝ] E) (h : F) :
    lam * ‖Tig A B μ lam h‖ ^ 2 + ⟪Tg A B μ (Tig A B μ lam h), Tig A B μ lam h⟫_ℝ =
      ⟪Tig A B μ lam h, h⟫_ℝ := by
  have hh := Tig_cancel hA hμ hlam B h
  set g := Tig A B μ lam h
  conv_rhs => rw [← hh]
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm]; ring

lemma Tig_norm (B : F →L[ℝ] E) (h : F) : ‖Tig A B μ lam h‖ ≤ ‖h‖ / lam := by
  have e := Tig_coercive hA hμ hlam B h
  have hp := (Tg_posSym hA hμ B).1 (Tig A B μ lam h)
  have hcs := real_inner_le_norm (Tig A B μ lam h) h
  rw [le_div_iff₀ hlam]
  set t := ‖Tig A B μ lam h‖
  have ht : 0 ≤ t := norm_nonneg _
  by_cases ht0 : t = 0
  · rw [ht0, zero_mul]; exact norm_nonneg _
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    nlinarith

lemma Tig_sym (B : F →L[ℝ] E) (a b : F) :
    ⟪Tig A B μ lam a, b⟫_ℝ = ⟪a, Tig A B μ lam b⟫_ℝ := by
  have ha := Tig_cancel hA hμ hlam B a
  have hb := Tig_cancel hA hμ hlam B b
  set a' := Tig A B μ lam a
  set b' := Tig A B μ lam b
  conv_lhs => rw [← hb]
  conv_rhs => rw [← ha]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [(Tg_posSym hA hμ B).2 a' b']

/-- Lemma B.3: `‖T^{-1} B* R u‖ ≤ ⟪u, R u⟫^{1/2} / (2 √λ)`. -/
lemma B3 (B : F →L[ℝ] E) (u : E) :
    ‖Tig A B μ lam (ContinuousLinearMap.adjoint B (Rg A μ u))‖ ≤
      Real.sqrt ⟪Rg A μ u, u⟫_ℝ / (2 * Real.sqrt lam) := by
  set x := Tig A B μ lam (ContinuousLinearMap.adjoint B (Rg A μ u))
  have e : lam * ‖x‖ ^ 2 + ⟪Tg A B μ x, x⟫_ℝ =
      ⟪x, ContinuousLinearMap.adjoint B (Rg A μ u)⟫_ℝ :=
    Tig_coercive hA hμ hlam B (ContinuousLinearMap.adjoint B (Rg A μ u))
  rw [ContinuousLinearMap.adjoint_inner_right] at e
  have hq : ⟪Tg A B μ x, x⟫_ℝ = ⟪Rg A μ (B x), B x⟫_ℝ := by
    rw [real_inner_comm, Tg_inner hA hμ, real_inner_comm]
  rw [hq] at e
  set w2 := ⟪Rg A μ u, u⟫_ℝ
  set q2 := ⟪Rg A μ (B x), B x⟫_ℝ
  have hw : 0 ≤ w2 := Rg_pos hA hμ u
  have hq0 : 0 ≤ q2 := Rg_pos hA hμ _
  have hcs := cs_pos (Rg A μ) (Rg_pos hA hμ) (Rg_sym hA hμ) u (B x)
  set c := ⟪Rg A μ u, B x⟫_ℝ
  have hc : ⟪B x, Rg A μ u⟫_ℝ = c := real_inner_comm _ _
  rw [hc] at e
  set a := Real.sqrt w2
  set b := Real.sqrt q2
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = w2 := Real.sq_sqrt hw
  have hb2 : b ^ 2 = q2 := Real.sq_sqrt hq0
  have hcab : c ≤ a * b := by
    have : c ^ 2 ≤ (a * b) ^ 2 := by rw [mul_pow, ha2, hb2]; exact hcs
    exact (abs_le_of_sq_le_sq' this (by positivity)).2
  have hx : lam * ‖x‖ ^ 2 ≤ a ^ 2 / 4 := by nlinarith [sq_nonneg (a / 2 - b)]
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  rw [le_div_iff₀ (by positivity)]
  have hsq : (‖x‖ * (2 * Real.sqrt lam)) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hlam.le]; nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) ha two_ne_zero).1 hsq

lemma B3' (B : F →L[ℝ] E) (u : E) :
    ‖Tig A B μ lam (ContinuousLinearMap.adjoint B (Rg A μ u))‖ ≤
      ‖u‖ / (2 * Real.sqrt (lam * μ)) := by
  refine (B3 hA hμ hlam B u).trans ?_
  have h1 : Real.sqrt ⟪Rg A μ u, u⟫_ℝ ≤ ‖u‖ / Real.sqrt μ := by
    rw [← Real.sqrt_sq (norm_nonneg u), ← Real.sqrt_div' _ hμ.le]
    exact Real.sqrt_le_sqrt (Rg_quad hA hμ u)
  rw [Real.sqrt_mul hlam.le]
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  calc Real.sqrt ⟪Rg A μ u, u⟫_ℝ / (2 * Real.sqrt lam)
      ≤ ‖u‖ / Real.sqrt μ / (2 * Real.sqrt lam) := by gcongr
    _ = ‖u‖ / (2 * (Real.sqrt lam * Real.sqrt μ)) := by field_simp

lemma Tig_opNorm (B : F →L[ℝ] E) : ‖Tig A B μ lam‖ ≤ 1 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  rw [one_div_mul_eq_div]; exact Tig_norm hA hμ hlam B y


end Gen

section GenE10

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Generic Lemma E.10 (deterministic operator deviation). -/
lemma E10_gen {A A' : E →L[ℝ] E} (hA : PosSym A) (hA' : PosSym A') {B B' : F →L[ℝ] E}
    {μ lam κx κ γ1 γz δz : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hκx : 0 ≤ κx)
    (hb : ∀ d, ⟪B d, Rg A μ (B d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2)
    (hb' : ∀ d, ⟪B' d, Rg A' μ (B' d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2)
    (hB' : ‖B'‖ ≤ κ) (h1 : ‖B' - B‖ ≤ γ1) (hz : ‖A' - A‖ ≤ γz)
    (hδ : ‖Rg A μ ∘L (A' - A)‖ ≤ δz) :
    ‖Tig A B μ lam ∘L (Tg A' B' μ - Tg A B μ)‖ ≤
      (κ * δz * γ1 + γ1 ^ 2) / (lam * μ) + γz * κx / (2 * Real.sqrt lam * μ) +
        γ1 / (2 * Real.sqrt (lam * μ)) + γ1 * κx / (lam * Real.sqrt μ) := by
  have hγ1 : 0 ≤ γ1 := (norm_nonneg _).trans h1
  have hγz : 0 ≤ γz := (norm_nonneg _).trans hz
  have hδz : 0 ≤ δz := (norm_nonneg _).trans hδ
  have hκ : 0 ≤ κ := (norm_nonneg _).trans hB'
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hslm : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (by positivity)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  set R := Rg A μ
  set R' := Rg A' μ
  set Ti := Tig A B μ lam
  set C := ContinuousLinearMap.adjoint (B' - B)
  set Bs := ContinuousLinearMap.adjoint B
  set v := R' (B' h)
  set w := R ((A - A') v)
  have hadj : ContinuousLinearMap.adjoint B' = Bs + C := by
    simp only [Bs, C, map_sub]; abel
  have hv : v = R ((B' - B) h) + R (B h) + w := by
    have e1 : v - R (B' h) = w := Rg_sub hA hμ hA' (B' h)
    have e2 : R (B' h) = R ((B' - B) h) + R (B h) := by
      rw [← map_add, ContinuousLinearMap.sub_apply, sub_add_cancel]
    rw [← e2]; exact sub_eq_iff_eq_add'.1 e1
  have key : (Ti ∘L (Tg A' B' μ - Tg A B μ)) h =
      Ti (C w) + Ti (C (R ((B' - B) h))) + Ti (C (R (B h))) + Ti (Bs w) +
        Ti (Bs (R ((B' - B) h))) := by
    have e : (Tg A' B' μ - Tg A B μ) h = ContinuousLinearMap.adjoint B' v - Bs (R (B h)) := rfl
    rw [ContinuousLinearMap.comp_apply, e, hadj, hv]
    simp only [ContinuousLinearMap.add_apply, map_add, map_sub]
    abel
  -- elementary bounds
  have hTi : ∀ y, ‖Ti y‖ ≤ ‖y‖ / lam := Tig_norm hA hμ hlam B
  have hC : ∀ y, ‖C y‖ ≤ γ1 * ‖y‖ := fun y => by
    refine apply_le_of_opNorm C ?_ y
    rw [show ‖C‖ = ‖B' - B‖ from ContinuousLinearMap.adjoint.norm_map _]; exact h1
  have hR : ∀ y, ‖R y‖ ≤ ‖y‖ / μ := Rg_norm hA hμ
  have hRd : ∀ y, ‖R ((A - A') y)‖ ≤ δz * ‖y‖ := fun y => by
    have e : (A - A') y = -((A' - A) y) := by simp
    rw [e, map_neg, norm_neg]
    exact apply_le_of_opNorm (R ∘L (A' - A)) hδ y
  have hv1 : ‖v‖ ≤ κ * ‖h‖ / μ := by
    refine (Rg_norm hA' hμ _).trans ?_
    gcongr; exact apply_le_of_opNorm B' hB' h
  have hv2 : ‖v‖ ≤ κx * ‖h‖ / Real.sqrt μ := Rg_bias hA' hμ hκx hb' h
  have hdB : ‖(B' - B) h‖ ≤ γ1 * ‖h‖ := apply_le_of_opNorm _ h1 h
  have hdA : ∀ y, ‖(A - A') y‖ ≤ γz * ‖y‖ := fun y => by
    have e : (A - A') y = -((A' - A) y) := by simp
    rw [e, norm_neg]; exact apply_le_of_opNorm _ hz y
  have n1 : ‖Ti (C w)‖ ≤ κ * δz * γ1 / (lam * μ) * ‖h‖ := by
    calc ‖Ti (C w)‖ ≤ ‖C w‖ / lam := hTi _
      _ ≤ γ1 * (δz * (κ * ‖h‖ / μ)) / lam := by
          gcongr
          exact (hC w).trans (mul_le_mul_of_nonneg_left ((hRd v).trans
            (mul_le_mul_of_nonneg_left hv1 hδz)) hγ1)
      _ = κ * δz * γ1 / (lam * μ) * ‖h‖ := by field_simp
  have n2 : ‖Ti (C (R ((B' - B) h)))‖ ≤ γ1 ^ 2 / (lam * μ) * ‖h‖ := by
    calc ‖Ti (C (R ((B' - B) h)))‖ ≤ ‖C (R ((B' - B) h))‖ / lam := hTi _
      _ ≤ γ1 * ((γ1 * ‖h‖) / μ) / lam := by
          gcongr
          exact (hC _).trans (mul_le_mul_of_nonneg_left ((hR _).trans
            (by gcongr)) hγ1)
      _ = γ1 ^ 2 / (lam * μ) * ‖h‖ := by field_simp
  have n3 : ‖Ti (C (R (B h)))‖ ≤ γ1 * κx / (lam * Real.sqrt μ) * ‖h‖ := by
    calc ‖Ti (C (R (B h)))‖ ≤ ‖C (R (B h))‖ / lam := hTi _
      _ ≤ γ1 * (κx * ‖h‖ / Real.sqrt μ) / lam := by
          gcongr
          exact (hC _).trans (mul_le_mul_of_nonneg_left (Rg_bias hA hμ hκx hb h) hγ1)
      _ = γ1 * κx / (lam * Real.sqrt μ) * ‖h‖ := by field_simp
  have n4 : ‖Ti (Bs w)‖ ≤ γz * κx / (2 * Real.sqrt lam * μ) * ‖h‖ := by
    calc ‖Ti (Bs w)‖ ≤ ‖(A - A') v‖ / (2 * Real.sqrt (lam * μ)) := B3' hA hμ hlam B _
      _ ≤ γz * (κx * ‖h‖ / Real.sqrt μ) / (2 * Real.sqrt (lam * μ)) := by
          gcongr
          exact (hdA v).trans (mul_le_mul_of_nonneg_left hv2 hγz)
      _ = γz * κx / (2 * Real.sqrt lam * μ) * ‖h‖ := by
          rw [Real.sqrt_mul hlam.le]
          field_simp
          rw [Real.sq_sqrt hμ.le]
  have n5 : ‖Ti (Bs (R ((B' - B) h)))‖ ≤ γ1 / (2 * Real.sqrt (lam * μ)) * ‖h‖ := by
    calc ‖Ti (Bs (R ((B' - B) h)))‖ ≤ ‖(B' - B) h‖ / (2 * Real.sqrt (lam * μ)) :=
          B3' hA hμ hlam B _
      _ ≤ γ1 * ‖h‖ / (2 * Real.sqrt (lam * μ)) := by gcongr
      _ = γ1 / (2 * Real.sqrt (lam * μ)) * ‖h‖ := by ring
  rw [key]
  have t1 := norm_add_le (Ti (C w) + Ti (C (R ((B' - B) h))) + Ti (C (R (B h))) + Ti (Bs w))
    (Ti (Bs (R ((B' - B) h))))
  have t2 := norm_add_le (Ti (C w) + Ti (C (R ((B' - B) h))) + Ti (C (R (B h)))) (Ti (Bs w))
  have t3 := norm_add_le (Ti (C w) + Ti (C (R ((B' - B) h)))) (Ti (C (R (B h))))
  have t4 := norm_add_le (Ti (C w)) (Ti (C (R ((B' - B) h))))
  have hsum : ((κ * δz * γ1 + γ1 ^ 2) / (lam * μ) + γz * κx / (2 * Real.sqrt lam * μ) +
        γ1 / (2 * Real.sqrt (lam * μ)) + γ1 * κx / (lam * Real.sqrt μ)) * ‖h‖ =
      κ * δz * γ1 / (lam * μ) * ‖h‖ + γ1 ^ 2 / (lam * μ) * ‖h‖ +
        γ1 * κx / (lam * Real.sqrt μ) * ‖h‖ + γz * κx / (2 * Real.sqrt lam * μ) * ‖h‖ +
        γ1 / (2 * Real.sqrt (lam * μ)) * ‖h‖ := by ring
  rw [hsum]
  linarith

end GenE10

end UniformKIV.F1L

namespace UniformKIV.F1L

section Gen2

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma PosSym.sub_sym {A A' : E →L[ℝ] E} (hA : PosSym A) (hA' : PosSym A') (x y : E) :
    ⟪(A' - A) x, y⟫_ℝ = ⟪x, (A' - A) y⟫_ℝ := by
  simp only [ContinuousLinearMap.sub_apply, inner_sub_left, inner_sub_right, hA.2, hA'.2]

/-- If `P, Q` are symmetric and `‖P Q‖ ≤ c` then `‖Q P x‖ ≤ c ‖x‖`. -/
lemma swap_norm {P Q : E →L[ℝ] E} (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQ : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) {c : ℝ} (h : ‖P ∘L Q‖ ≤ c) (x : E) :
    ‖Q (P x)‖ ≤ c * ‖x‖ := by
  set y := Q (P x)
  have h1 : ‖y‖ ^ 2 = ⟪x, P (Q y)⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    show ⟪Q (P x), Q (P x)⟫_ℝ = _
    rw [hQ, hP]
  have h2 : ⟪x, P (Q y)⟫_ℝ ≤ ‖x‖ * (c * ‖y‖) :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (apply_le_of_opNorm (P ∘L Q) h y) (norm_nonneg _))
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  by_cases hy : ‖y‖ = 0
  · rw [hy]; positivity
  have : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
  nlinarith

variable {A A' : E →L[ℝ] E} (hA : PosSym A) (hA' : PosSym A') {μ : ℝ} (hμ : 0 < μ)
include hA hA' hμ

/-- Lemma E.8: `‖(A'+μ)^{-1} - (A+μ)^{-1}‖ ≤ δ(1+2δ)/μ`. -/
lemma E8 {δ : ℝ} (hδ : ‖Rg A μ ∘L (A' - A)‖ ≤ δ) (hδ2 : δ ≤ 1 / 2) (x : E) :
    ‖Rg A' μ x - Rg A μ x‖ ≤ δ * (1 + 2 * δ) / μ * ‖x‖ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have e := Rg_sub hA hμ hA' x
  set y := Rg A' μ x - Rg A μ x
  have hy' : Rg A' μ x = Rg A μ x + y := by simp [y]
  have hRd : ∀ z, ‖Rg A μ ((A - A') z)‖ ≤ δ * ‖z‖ := fun z => by
    have e2 : (A - A') z = -((A' - A) z) := by simp
    rw [e2, map_neg, norm_neg]
    exact apply_le_of_opNorm (Rg A μ ∘L (A' - A)) hδ z
  have h1 : ‖y‖ ≤ δ * (‖Rg A μ x‖ + ‖y‖) := by
    calc ‖y‖ = ‖Rg A μ ((A - A') (Rg A' μ x))‖ := by rw [e]
      _ ≤ δ * ‖Rg A' μ x‖ := hRd _
      _ ≤ δ * (‖Rg A μ x‖ + ‖y‖) := by
          rw [hy']; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ0
  have h2 : ‖Rg A μ x‖ ≤ ‖x‖ / μ := Rg_norm hA hμ x
  have h3 : (1 - δ) * ‖y‖ ≤ δ * (‖x‖ / μ) := by nlinarith
  have hx : 0 ≤ ‖x‖ / μ := by positivity
  have key : δ * (‖x‖ / μ) ≤ (1 - δ) * (δ * (1 + 2 * δ) * (‖x‖ / μ)) := by
    have : 0 ≤ δ ^ 2 * (1 - 2 * δ) * (‖x‖ / μ) := by
      apply mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hx
    nlinarith
  have h4 : (1 - δ) * ‖y‖ ≤ (1 - δ) * (δ * (1 + 2 * δ) * (‖x‖ / μ)) := h3.trans key
  have h5 : ‖y‖ ≤ δ * (1 + 2 * δ) * (‖x‖ / μ) :=
    le_of_mul_le_mul_left h4 (by linarith)
  calc ‖y‖ ≤ δ * (1 + 2 * δ) * (‖x‖ / μ) := h5
    _ = δ * (1 + 2 * δ) / μ * ‖x‖ := by ring

end Gen2

section Gen3

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Lemma F.4: `‖(T̂+λ)^{-1}x - (T+λ)^{-1}x‖ ≤ 2δ ‖(T̂+λ)^{-1}x‖`. -/
lemma F4 {T T' : F →L[ℝ] F} (hT : PosSym T) (hT' : PosSym T') {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ : ‖Rg T' lam ∘L (T' - T)‖ ≤ δ) (hδ2 : δ ≤ 1 / 2) (x : F) :
    ‖Rg T' lam x - Rg T lam x‖ ≤ 2 * δ * ‖Rg T' lam x‖ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have e := Rg_sub hT' hlam hT x
  set z := Rg T lam x - Rg T' lam x
  have hz' : Rg T lam x = Rg T' lam x + z := by simp [z]
  have h1 : ‖z‖ ≤ δ * (‖Rg T' lam x‖ + ‖z‖) := by
    calc ‖z‖ = ‖Rg T' lam ((T' - T) (Rg T lam x))‖ := by rw [e]
      _ ≤ δ * ‖Rg T lam x‖ := apply_le_of_opNorm (Rg T' lam ∘L (T' - T)) hδ _
      _ ≤ δ * (‖Rg T' lam x‖ + ‖z‖) := by
          rw [hz']; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ0
  rw [norm_sub_rev]
  nlinarith [norm_nonneg z, norm_nonneg (Rg T' lam x)]

/-- Lemma F.3: `‖T^{-1}(T̂-T)‖ ≤ δ ≤ 1/2` implies `‖T̂^{-1}(T̂-T)‖ ≤ 3δ`. -/
lemma F3 {T T' : F →L[ℝ] F} (hT : PosSym T) (hT' : PosSym T') {lam : ℝ} (hlam : 0 < lam)
    {δ : ℝ} (hδ : ‖Rg T lam ∘L (T' - T)‖ ≤ δ) (hδ2 : δ ≤ 1 / 2) :
    ‖Rg T' lam ∘L (T' - T)‖ ≤ 3 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hδ' : ‖Rg T lam ∘L (T - T')‖ ≤ δ := by
    have : Rg T lam ∘L (T - T') = -(Rg T lam ∘L (T' - T)) := by
      ext y; simp
    rw [this, norm_neg]; exact hδ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have h1 := F4 hT' hT hlam hδ' hδ2 ((T' - T) w)
  have h2 : ‖Rg T lam ((T' - T) w)‖ ≤ δ * ‖w‖ := apply_le_of_opNorm _ hδ w
  have h3 : ‖Rg T' lam ((T' - T) w)‖ ≤ ‖Rg T lam ((T' - T) w)‖ +
      ‖Rg T lam ((T' - T) w) - Rg T' lam ((T' - T) w)‖ := by
    have := norm_sub_le (Rg T lam ((T' - T) w)) (Rg T lam ((T' - T) w) - Rg T' lam ((T' - T) w))
    simpa using this
  show ‖Rg T' lam ((T' - T) w)‖ ≤ 3 * δ * ‖w‖
  have hw : 0 ≤ ‖w‖ := norm_nonneg _
  nlinarith [norm_nonneg (Rg T lam ((T' - T) w))]

end Gen3

section Gen4

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- `‖(T+λ)^{-1} T x‖ ≤ ‖x‖`. -/
lemma Tig_Tg {A : E →L[ℝ] E} (hA : PosSym A) {μ : ℝ} (hμ : 0 < μ) {lam : ℝ} (hlam : 0 < lam)
    (B : F →L[ℝ] E) (x : F) : ‖Tig A B μ lam (Tg A B μ x)‖ ≤ ‖x‖ := by
  have hT := Tg_posSym hA hμ B
  set y := Tig A B μ lam x
  have hc : Tg A B μ y + lam • y = x := Tig_cancel hA hμ hlam B x
  have e : Tig A B μ lam (Tg A B μ x) = x - lam • y := by
    show Rg (Tg A B μ) lam (Tg A B μ x) = x - lam • y
    apply Rg_of_eq hT hlam
    rw [map_sub, map_smul, smul_sub]
    have hc' : lam • Tg A B μ y + lam • lam • y = lam • x := by rw [← smul_add, hc]
    calc Tg A B μ x - lam • Tg A B μ y + (lam • x - lam • lam • y)
        = Tg A B μ x - (lam • Tg A B μ y + lam • lam • y) + lam • x := by abel
      _ = Tg A B μ x := by rw [hc']; abel
  rw [e]
  have hco := Tig_coercive hA hμ hlam B x
  have hp := hT.1 y
  have hn : ‖x - lam • y‖ ^ 2 = ‖x‖ ^ 2 - 2 * lam * ⟪y, x⟫_ℝ + lam ^ 2 * ‖y‖ ^ 2 := by
    rw [@norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, abs_of_pos hlam,
      real_inner_comm]; ring
  have hsq : ‖x - lam • y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hn]; nlinarith [sq_nonneg lam, norm_nonneg y]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

end Gen4

end UniformKIV.F1L

namespace UniformKIV.F1L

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
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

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

lemma Sz_posSym (hM : Standing M κx κz σbar) : PosSym (Sz M) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [real_inner_comm, inner_Sz M hM]
    refine integral_nonneg fun o => ?_
    simp only [Pi.zero_apply]
    rw [real_inner_comm (M.ϕ o.1) a]; exact mul_self_nonneg _
  · rw [real_inner_comm, inner_Sz M hM, inner_Sz M hM]
    congr 1; ext o; rw [real_inner_comm b, real_inner_comm a]; ring

/-- Population AM–GM domination `2⟪S d, g⟫ ≤ ⟪S_z g, g⟫ + κx²‖d‖²`. -/
lemma pop_AM (hM : Standing M κx κz σbar) (y : Hz) (d : Hx) :
    2 * ⟪S M d, y⟫_ℝ ≤ ⟪Sz M y, y⟫_ℝ + κx ^ 2 * ‖d‖ ^ 2 := by
  have := hM.1
  have hA : ⟪y, S M d⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ ∂M.P := inner_S M hM y d
  have hQ : ⟪y, Sz M y⟫_ℝ = ∫ o, ⟪y, M.ϕ o.1⟫_ℝ ^ 2 ∂M.P := by
    rw [inner_Sz M hM y y]; congr 1; funext o; rw [real_inner_comm (M.ϕ o.1) y, sq]
  have hm1 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ) :=
    (measurable_const.inner hM.2.2.1).comp measurable_fst
  have hm2 : Measurable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ) :=
    (hM.2.1.inner measurable_const).comp (measurable_fst.comp measurable_snd)
  have hb1 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪y, M.ϕ o.1⟫_ℝ| ≤ ‖y‖ * κz := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hM.2.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb2 : ∀ o : 𝒵 × 𝒳 × ℝ, |⟪M.ψ o.2.1, d⟫_ℝ| ≤ κx * ‖d‖ := fun o =>
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
      (norm_nonneg _))
  have hb22 : ∀ o : 𝒵 × 𝒳 × ℝ, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ≤ (κx * ‖d‖) ^ 2 := fun o => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have intb : ∀ (f : 𝒵 × 𝒳 × ℝ → ℝ), Measurable f → ∀ C, (∀ o, |f o| ≤ C) →
      Integrable f M.P := by
    intro f hf C hb
    refine Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall ?_)
    intro o; rw [Real.norm_eq_abs]; exact hb o
  have iab : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) M.P := by
    refine intb _ (hm1.mul hm2) (‖y‖ * κz * (κx * ‖d‖)) fun o => ?_
    rw [abs_mul]
    exact mul_le_mul (hb1 o) (hb2 o) (abs_nonneg _) ((abs_nonneg _).trans (hb1 o))
  have ia2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪y, M.ϕ o.1⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm1.pow_const 2) ((‖y‖ * κz) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb1 o) 2
  have ib2 : Integrable (fun o : 𝒵 × 𝒳 × ℝ => ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) M.P := by
    refine intb _ (hm2.pow_const 2) ((κx * ‖d‖) ^ 2) fun o => ?_
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb2 o) 2
  have h2ab : ∫ o, 2 * (⟪y, M.ϕ o.1⟫_ℝ * ⟪M.ψ o.2.1, d⟫_ℝ) ∂M.P ≤
      ∫ o, (⟪y, M.ϕ o.1⟫_ℝ ^ 2 + ⟪M.ψ o.2.1, d⟫_ℝ ^ 2) ∂M.P :=
    integral_mono (iab.const_mul 2) (ia2.add ib2) fun o => by
      nlinarith [sq_nonneg (⟪y, M.ϕ o.1⟫_ℝ - ⟪M.ψ o.2.1, d⟫_ℝ)]
  have hb2i : ∫ o, ⟪M.ψ o.2.1, d⟫_ℝ ^ 2 ∂M.P ≤ (κx * ‖d‖) ^ 2 := by
    have := integral_mono ib2 (integrable_const ((κx * ‖d‖) ^ 2)) hb22
    simpa [integral_const, probReal_univ] using this
  rw [integral_const_mul, integral_add ia2 ib2, ← hA, ← hQ] at h2ab
  rw [real_inner_comm y (S M d), real_inner_comm y (Sz M y)]
  nlinarith

/-! ### Empirical operators -/

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SzHat_inner (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (x y : Hz) :
    ⟪SzHat M n D x, y⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, ⟪M.ϕ (D i).1, x⟫_ℝ * ⟪M.ϕ (D i).1, y⟫_ℝ := by
  simp only [SzHat, Szi, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    outer_apply, inner_smul_left, sum_inner, RCLike.conj_to_real]

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SHat_inner (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (d : Hx) (g : Hz) :
    ⟪SHat M n D d, g⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, ⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ := by
  simp only [SHat, Si, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    outer_apply, inner_smul_left, sum_inner, RCLike.conj_to_real]

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SzHat_posSym (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) : PosSym (SzHat M n D) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · rw [SzHat_inner]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  · rw [real_inner_comm (SzHat M n D b) a, SzHat_inner, SzHat_inner]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma emp_AM [MeasurableSpace Hx] [MeasurableSpace Hz] (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ) (g : Hz) (d : Hx) :
    2 * ⟪SHat M n D d, g⟫_ℝ ≤ ⟪SzHat M n D g, g⟫_ℝ + κx ^ 2 * ‖d‖ ^ 2 := by
  rw [SHat_inner, SzHat_inner]
  set K := κx ^ 2 * ‖d‖ ^ 2
  have hpt : ∀ i : Fin n, 2 * (⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ) ≤
      ⟪M.ϕ (D i).1, g⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ + K := fun i => by
    have hb : |⟪M.ψ (D i).2.1, d⟫_ℝ| ≤ κx * ‖d‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hM.2.2.2.2.2.2.1 _)
        (norm_nonneg _))
    have hb2 : ⟪M.ψ (D i).2.1, d⟫_ℝ ^ 2 ≤ K := by
      rw [← sq_abs]; calc |⟪M.ψ (D i).2.1, d⟫_ℝ| ^ 2 ≤ (κx * ‖d‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = K := by ring
    nlinarith [sq_nonneg (⟪M.ψ (D i).2.1, d⟫_ℝ - ⟪M.ϕ (D i).1, g⟫_ℝ)]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hNi : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hN.ne'
  have h2 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hN.le)
  calc 2 * ((n : ℝ)⁻¹ * ∑ i, ⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ)
      = (n : ℝ)⁻¹ * (2 * ∑ i, ⟪M.ψ (D i).2.1, d⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ) := by ring
    _ ≤ (n : ℝ)⁻¹ * (∑ i, ⟪M.ϕ (D i).1, g⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ + n * K) := h2
    _ = (n : ℝ)⁻¹ * ∑ i, ⟪M.ϕ (D i).1, g⟫_ℝ * ⟪M.ϕ (D i).1, g⟫_ℝ + ((n : ℝ)⁻¹ * n) * K := by
        ring
    _ = _ := by rw [hNi, one_mul]

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma SHat_norm [MeasurableSpace Hx] [MeasurableSpace Hz] (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ) : ‖SHat M n D‖ ≤ κx * κz := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  unfold SHat
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hN.le)]
  have h1 : ‖∑ i, Si M (D i)‖ ≤ ∑ _i : Fin n, κx * κz := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_outer_le _ _).trans ?_
    rw [mul_comm κx]
    exact mul_le_mul (hM.2.2.2.2.2.2.2.1 _) (hM.2.2.2.2.2.2.1 _) (norm_nonneg _) hM.2.2.2.2.1.le
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  calc (n : ℝ)⁻¹ * ‖∑ i, Si M (D i)‖ ≤ (n : ℝ)⁻¹ * (n * (κx * κz)) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN.le)
    _ = κx * κz := by field_simp

end Model

end UniformKIV.F1L


namespace UniformKIV.F1L

open Complex
lemma integral_sq_gaussianReal (v : NNReal) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at h
  simpa using h

lemma integrable_sq_gaussianReal (v : NNReal) : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) :=
  (memLp_id_gaussianReal 2).integrable_sq

variable {n : ℕ}

instance multLaw_prob : IsProbabilityMeasure (multLaw n) := by
  unfold multLaw; infer_instance

/-- A linear form in the multipliers. -/
noncomputable def lin (c : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, c i j * h i j

lemma lin_cont (c : Fin n → Fin n → ℝ) : Continuous (lin c) := by
  unfold lin; fun_prop

/-- `Σ c²` as a nonnegative real. -/
noncomputable def sq2 (c : Fin n → Fin n → ℝ) : NNReal :=
  ⟨∑ i, ∑ j, c i j ^ 2, by positivity⟩

lemma lin_law (c : Fin n → Fin n → ℝ) : (multLaw n).map (lin c) = gaussianReal 0 (sq2 c) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_apply_real, integral_map (lin_cont c).measurable.aemeasurable (by fun_prop),
    charFun_gaussianReal]
  have e : ∀ h : Fin n → Fin n → ℝ, cexp (↑t * ↑(lin c h) * I) =
      ∏ i, ∏ j, cexp (↑(t * c i j) * ↑(h i j) * I) := by
    intro h
    have : ↑t * ↑(lin c h) * I = ∑ i, ∑ j, ↑(t * c i j) * ↑(h i j) * I := by
      simp only [lin, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_sum]
  simp_rw [e]
  unfold multLaw
  rw [integral_fintype_prod_eq_prod (fun i (x : Fin n → ℝ) => ∏ j, cexp (↑(t * c i j) * ↑(x j) * I))]
  rw [Finset.prod_congr rfl (fun i _ =>
    integral_fintype_prod_eq_prod (fun j (x : ℝ) => cexp (↑(t * c i j) * ↑x * I))
      (μ := fun _ => gaussianReal 0 1))]
  have e2 : ∀ s : ℝ, ∫ x, cexp (↑s * ↑x * I) ∂gaussianReal 0 1 = cexp (-(↑s ^ 2 / 2)) := by
    intro s
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [e2, ← Complex.exp_sum]
  congr 1
  rw [show ((sq2 c : ℝ) : ℂ) = ((∑ i, ∑ j, c i j ^ 2 : ℝ) : ℂ) from rfl]
  push_cast
  rw [mul_zero, zero_mul, zero_sub, Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma lin_sq_int (c : Fin n → Fin n → ℝ) : Integrable (fun h => lin c h ^ 2) (multLaw n) := by
  have hm := (lin_cont c).measurable
  have := integrable_sq_gaussianReal (sq2 c)
  rw [← lin_law c] at this
  exact (integrable_map_measure (continuous_pow 2).aestronglyMeasurable hm.aemeasurable).1 this

lemma lin_sq_integral (c : Fin n → Fin n → ℝ) :
    ∫ h, lin c h ^ 2 ∂(multLaw n) = ∑ i, ∑ j, c i j ^ 2 := by
  have hm := (lin_cont c).measurable
  have e : ∫ h, lin c h ^ 2 ∂(multLaw n) = ∫ x, x ^ 2 ∂((multLaw n).map (lin c)) :=
    (integral_map hm.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
  rw [e, lin_law, integral_sq_gaussianReal]; rfl

lemma lin_add (a b : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) :
    lin (a + b) h = lin a h + lin b h := by
  simp only [lin, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma lin_sub (a b : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) :
    lin (a - b) h = lin a h - lin b h := by
  simp only [lin, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma lin_mul_eq (a b : Fin n → Fin n → ℝ) (h : Fin n → Fin n → ℝ) :
    lin a h * lin b h = (lin (a + b) h ^ 2 - lin (a - b) h ^ 2) / 4 := by
  rw [lin_add, lin_sub]; ring

lemma lin_mul_int (a b : Fin n → Fin n → ℝ) :
    Integrable (fun h => lin a h * lin b h) (multLaw n) := by
  simp_rw [lin_mul_eq]
  exact ((lin_sq_int _).sub (lin_sq_int _)).div_const 4

lemma lin_mul_integral (a b : Fin n → Fin n → ℝ) :
    ∫ h, lin a h * lin b h ∂(multLaw n) = ∑ i, ∑ j, a i j * b i j := by
  simp_rw [lin_mul_eq]
  rw [integral_div, integral_sub (lin_sq_int _) (lin_sq_int _), lin_sq_integral, lin_sq_integral]
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The unit coefficient array at `(i, j)`. -/
noncomputable def unit (i j : Fin n) : Fin n → Fin n → ℝ := fun k l => if k = i ∧ l = j then 1 else 0

lemma lin_unit (i j : Fin n) (h : Fin n → Fin n → ℝ) : lin (unit i j) h = h i j := by
  simp only [lin, unit, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma inner_bsum (w : Fin n → Fin n → E) (h : Fin n → Fin n → ℝ) (y : E) :
    ⟪∑ i, ∑ j, h i j • w i j, y⟫_ℝ = lin (fun i j => ⟪w i j, y⟫_ℝ) h := by
  simp only [lin, sum_inner, inner_smul_left, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `E‖Σ h_{ij} w_{ij}‖² = Σ ‖w_{ij}‖²` for i.i.d. standard Gaussian multipliers. -/
lemma bsum_sq_integral (w : Fin n → Fin n → E) :
    ∫ h, ‖∑ i, ∑ j, h i j • w i j‖ ^ 2 ∂(multLaw n) = ∑ i, ∑ j, ‖w i j‖ ^ 2 := by
  have e : ∀ h : Fin n → Fin n → ℝ, ‖∑ i, ∑ j, h i j • w i j‖ ^ 2 =
      ∑ i, ∑ j, lin (unit i j) h * lin (fun k l => ⟪w i j, w k l⟫_ℝ) h := by
    intro h
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, lin_unit, real_inner_comm, inner_bsum]
    congr 1
    simp only [lin]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm]
  simp_rw [e]
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => lin_mul_int _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ fun j _ => lin_mul_int _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lin_mul_integral, ← real_inner_self_eq_norm_sq]
  simp only [unit, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · simp

lemma bsum_sq_int (w : Fin n → Fin n → E) :
    Integrable (fun h => ‖∑ i, ∑ j, h i j • w i j‖ ^ 2) (multLaw n) := by
  have e : (fun h : Fin n → Fin n → ℝ => ‖∑ i, ∑ j, h i j • w i j‖ ^ 2) =
      fun h => ∑ i, ∑ j, lin (unit i j) h * lin (fun k l => ⟪w i j, w k l⟫_ℝ) h := by
    funext h
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, lin_unit, real_inner_comm, inner_bsum]
    congr 1
    simp only [lin]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_comm]
  rw [e]
  exact integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => lin_mul_int _ _

lemma dsum_cs (a b : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, a i j * b i j ≤
      Real.sqrt (∑ i, ∑ j, a i j ^ 2) * Real.sqrt (∑ i, ∑ j, b i j ^ 2) := by
  calc ∑ i, ∑ j, a i j * b i j
      ≤ ∑ i, Real.sqrt (∑ j, a i j ^ 2) * Real.sqrt (∑ j, b i j ^ 2) :=
        Finset.sum_le_sum fun i _ => Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ Real.sqrt (∑ i, Real.sqrt (∑ j, a i j ^ 2) ^ 2) *
          Real.sqrt (∑ i, Real.sqrt (∑ j, b i j ^ 2) ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        congr 2
        · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)
        · exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (by positivity)

/-- Lemma B.9 for a finite Gaussian sum: `P(‖Σ h_ij w_ij‖ > C_η (Σ‖w_ij‖²)^{1/2}) ≤ η`. -/
lemma gauss_tail (w : Fin n → Fin n → E) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    (multLaw n {h | Ceta η * Real.sqrt (∑ i, ∑ j, ‖w i j‖ ^ 2) <
      ‖∑ i, ∑ j, h i j • w i j‖}).toReal ≤ η := by
  set L := Real.sqrt (∑ i, ∑ j, ‖w i j‖ ^ 2) with hLdef
  have hL0 : 0 ≤ L := Real.sqrt_nonneg _
  rcases hL0.lt_or_eq with hL | hL
  swap
  · have hs : ∑ i, ∑ j, ‖w i j‖ ^ 2 = 0 := by
      have := hL.symm; rw [hLdef, Real.sqrt_eq_zero (by positivity)] at this; exact this
    have hw : ∀ i j, w i j = 0 := by
      intro i j
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hs i
        (Finset.mem_univ _)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 h1 j
        (Finset.mem_univ _)
      simpa using h2
    have : {h : Fin n → Fin n → ℝ | Ceta η * L < ‖∑ i, ∑ j, h i j • w i j‖} = ∅ := by
      ext h; simp [hw, ← hL]
    rw [this]; simp; exact hη0.le
  set f : (Fin n → Fin n → ℝ) → ℝ := fun h => ‖∑ i, ∑ j, h i j • w i j‖ with hf
  have hLip : ∀ X Y, |f X - f Y| ≤ L * GaussianMatrix.frobNorm (Matrix.of X - Matrix.of Y) := by
    intro X Y
    have e : ∑ i, ∑ j, X i j • w i j - ∑ i, ∑ j, Y i j • w i j =
        ∑ i, ∑ j, (X i j - Y i j) • w i j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_smul]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    refine (dsum_cs (fun i j => |X i j - Y i j|) (fun i j => ‖w i j‖)).trans ?_
    rw [mul_comm]
    apply le_of_eq
    congr 1
    simp [GaussianMatrix.frobNorm, GaussianMatrix.frobSq, sq_abs]
  set t := Real.sqrt (2 * Real.log (1 / η)) with ht
  have hlog : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη0]; linarith)
  obtain ⟨hint, htail⟩ := GaussianMatrix.gaussian_concentration (p := n) (m := n) f L hL hLip t
    (Real.sqrt_nonneg _)
  have heq : GaussianMatrix.gaussianMatrix n n = multLaw n := rfl
  rw [heq] at hint htail
  -- the mean is at most `L`
  have hsq : ∫ h, f h ^ 2 ∂(multLaw n) = L ^ 2 := by
    rw [hLdef, Real.sq_sqrt (by positivity)]
    exact bsum_sq_integral w
  have hmeas : AEStronglyMeasurable f (multLaw n) := hint.aestronglyMeasurable
  have hmem : MemLp f 2 (multLaw n) :=
    (memLp_two_iff_integrable_sq hmeas).2 (bsum_sq_int w)
  have hvar := variance_nonneg f (multLaw n)
  rw [variance_eq_sub hmem] at hvar
  have hf2 : ∫ h, (f ^ 2) h ∂(multLaw n) = L ^ 2 := by
    rw [← hsq]; rfl
  rw [hf2] at hvar
  have hm : ∫ h, f h ∂(multLaw n) ≤ L := by
    have h1 : (∫ h, f h ∂(multLaw n)) ^ 2 ≤ L ^ 2 := by linarith
    exact abs_le_of_sq_le_sq' h1 hL0 |>.2
  have hexp : Real.exp (-t ^ 2 / 2) = η := by
    rw [ht, Real.sq_sqrt (by positivity)]
    rw [show -(2 * Real.log (1 / η)) / 2 = Real.log η by
      rw [one_div, Real.log_inv]; ring]
    exact Real.exp_log hη0
  rw [hexp] at htail
  have hsub : {h : Fin n → Fin n → ℝ | Ceta η * L < ‖∑ i, ∑ j, h i j • w i j‖} ⊆
      {X | (∫ Y, f Y ∂(multLaw n)) + L * t ≤ f X} := by
    intro X hX
    simp only [Set.mem_setOf_eq] at hX ⊢
    have : Ceta η * L = L + L * t := by rw [Ceta]; ring
    rw [this] at hX
    show _ ≤ ‖∑ i, ∑ j, X i j • w i j‖
    linarith
  have := (measure_mono hsub).trans htail
  calc (multLaw n {h | Ceta η * L < ‖∑ i, ∑ j, h i j • w i j‖}).toReal
      ≤ (ENNReal.ofReal η).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
    _ = η := ENNReal.toReal_ofReal hη0.le

/-! ### The bootstrap linear form -/

/-- `G(c) = (1/n) Σ_i Σ_j (h_ij/√2)(c_i - c_j)`. -/
noncomputable def Gb (c : Fin n → E) (hm : Fin n → Fin n → ℝ) : E :=
  (n : ℝ)⁻¹ • ∑ i, ∑ j, (hm i j / Real.sqrt 2) • (c i - c j)

/-- The coefficients of `G(c)`. -/
noncomputable def wG (c : Fin n → E) (i j : Fin n) : E :=
  ((n : ℝ)⁻¹ / Real.sqrt 2) • (c i - c j)

lemma Gb_eq (c : Fin n → E) (hm : Fin n → Fin n → ℝ) :
    Gb c hm = ∑ i, ∑ j, hm i j • wG c i j := by
  unfold Gb wG
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, smul_smul]; congr 1; ring

lemma wG_sum (hn : 1 ≤ n) (c : Fin n → E) :
    ∑ i, ∑ j, ‖wG c i j‖ ^ 2 ≤ 2 * ((n : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ 2) := by
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  have hpt : ∀ i j, ‖wG c i j‖ ^ 2 ≤ ((n : ℝ)⁻¹) ^ 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2) := by
    intro i j
    unfold wG
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    have h1 : ‖c i - c j‖ ^ 2 ≤ 2 * ‖c i‖ ^ 2 + 2 * ‖c j‖ ^ 2 := by
      have := norm_sub_le (c i) (c j)
      nlinarith [norm_nonneg (c i - c j), norm_nonneg (c i), norm_nonneg (c j),
        sq_nonneg (‖c i‖ - ‖c j‖)]
    have h2 : 0 ≤ ((n : ℝ)⁻¹) ^ 2 := by positivity
    calc ((n : ℝ)⁻¹) ^ 2 / 2 * ‖c i - c j‖ ^ 2
        ≤ ((n : ℝ)⁻¹) ^ 2 / 2 * (2 * ‖c i‖ ^ 2 + 2 * ‖c j‖ ^ 2) := by gcongr
      _ = _ := by ring
  calc ∑ i, ∑ j, ‖wG c i j‖ ^ 2
      ≤ ∑ i, ∑ j, ((n : ℝ)⁻¹) ^ 2 * (‖c i‖ ^ 2 + ‖c j‖ ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = 2 * ((n : ℝ)⁻¹ * ∑ i, ‖c i‖ ^ 2) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp
        ring

lemma Gb_add (c d : Fin n → E) (hm : Fin n → Fin n → ℝ) :
    Gb (c + d) hm = Gb c hm + Gb d hm := by
  unfold Gb
  rw [← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add]; congr 1; simp only [Pi.add_apply]; abel

lemma Gb_map {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    (L : E →L[ℝ] E') (c : Fin n → E) (hm : Fin n → Fin n → ℝ) :
    Gb (fun i => L (c i)) hm = L (Gb c hm) := by
  unfold Gb
  simp only [map_smul, map_sum, map_sub]

/-! ### Empirical root-mean-square -/

/-- `rms f = (n^{-1} Σ f_i²)^{1/2}`. -/
noncomputable def rms (f : Fin n → ℝ) : ℝ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i, f i ^ 2)

lemma rms_nonneg (f : Fin n → ℝ) : 0 ≤ rms f := Real.sqrt_nonneg _

lemma rms_le_of {f : Fin n → ℝ} {G : ℝ} (h : (n : ℝ)⁻¹ * ∑ i, f i ^ 2 ≤ G) :
    rms f ≤ Real.sqrt G := Real.sqrt_le_sqrt h

lemma rms_add (f g : Fin n → ℝ) : rms (fun i => f i + g i) ≤ rms f + rms g := by
  unfold rms
  have hN : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  rw [Real.sqrt_mul hN, Real.sqrt_mul hN, Real.sqrt_mul hN, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  have e1 := Real.sq_sqrt (show 0 ≤ ∑ i, f i ^ 2 by positivity)
  have e2 := Real.sq_sqrt (show 0 ≤ ∑ i, g i ^ 2 by positivity)
  have : ∑ i, (f i + g i) ^ 2 = ∑ i, f i ^ 2 + 2 * ∑ i, f i * g i + ∑ i, g i ^ 2 := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this]
  nlinarith

lemma rms_mono {f g : Fin n → ℝ} (h : ∀ i, |f i| ≤ g i) : rms f ≤ rms g := by
  unfold rms
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

lemma rms_cmul (c : ℝ) (f : Fin n → ℝ) : rms (fun i => c * f i) = |c| * rms f := by
  unfold rms
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  simp only [mul_pow, ← Finset.mul_sum]; ring

lemma rms_const (hn : 1 ≤ n) (c : ℝ) : rms (fun _ : Fin n => c) = |c| := by
  unfold rms
  have hN : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul, Real.sqrt_sq_eq_abs]

/-- On the good Gaussian event, `‖G(c)‖ ≤ C_η √2 rms(‖c‖)`. -/
lemma Gb_bound (hn : 1 ≤ n) (c : Fin n → E) {η : ℝ} (hη0 : 0 < η)
    (hm : Fin n → Fin n → ℝ)
    (hgood : ¬ (Ceta η * Real.sqrt (∑ i, ∑ j, ‖wG c i j‖ ^ 2) < ‖∑ i, ∑ j, hm i j • wG c i j‖)) :
    ‖Gb c hm‖ ≤ Ceta η * (Real.sqrt 2 * rms (fun i => ‖c i‖)) := by
  rw [Gb_eq]
  have hC : 0 ≤ Ceta η := by unfold Ceta; positivity
  refine (not_lt.1 hgood).trans (mul_le_mul_of_nonneg_left ?_ hC)
  unfold rms
  rw [← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (wG_sum hn c)

end UniformKIV.F1L

namespace UniformKIV.F1L

section Rank1

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

lemma out_le (x : F) (y v : E) : ‖outer x y v‖ ≤ ‖x‖ * ‖y‖ * ‖v‖ := by
  rw [outer_apply, norm_smul, Real.norm_eq_abs]
  have := abs_real_inner_le_norm y v
  calc |⟪y, v⟫_ℝ| * ‖x‖ ≤ ‖y‖ * ‖v‖ * ‖x‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

lemma out_R {A : E →L[ℝ] E} (hA : PosSym A) {μ : ℝ} (hμ : 0 < μ) (x : F) (y v : E) :
    ‖outer x y (Rg A μ v)‖ ≤ ‖x‖ * ‖Rg A μ y‖ * ‖v‖ := by
  rw [outer_apply, norm_smul, Real.norm_eq_abs, ← Rg_sym hA hμ]
  have := abs_real_inner_le_norm (Rg A μ y) v
  calc |⟪Rg A μ y, v⟫_ℝ| * ‖x‖ ≤ ‖Rg A μ y‖ * ‖v‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring

lemma norm7 (a b c d e f g : E) :
    ‖a + b - c + d + e + f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_sub_le (a + b - c + d + e + f) g
  have h2 := norm_add_le (a + b - c + d + e) f
  have h3 := norm_add_le (a + b - c + d) e
  have h4 := norm_add_le (a + b - c) d
  have h5 := norm_sub_le (a + b) c
  have h6 := norm_add_le a b
  linarith

end Rank1

section Boot

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz)

/-- The argument `ŵ_i` of `V̂_i = T̂^{-1} ŵ_i`. -/
noncomputable def wHat (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (i : Fin n) : Hx :=
  SHatStar M n D (RzHat M n D μ (residHat M n D μ lam i • M.ϕ (D i).1)) +
    outer (M.ψ (D i).2.1) (M.ϕ (D i).1) (RzHat M n D μ (EnResPhi M n D μ lam)) -
    SHatStar M n D (RzHat M n D μ (Szi M (D i) (RzHat M n D μ (EnResPhi M n D μ lam))))

/-- The argument `w_i` of `V_i = T^{-1} w_i`. -/
noncomputable def wPop (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (i : Fin n) : Hx :=
  Sstar M (Rz M μ (((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1)) +
    outer (M.ψ (D i).2.1) (M.ϕ (D i).1) (Rz M μ (S M (M.h0 - hml M μ lam))) -
    Sstar M (Rz M μ (Szi M (D i) (Rz M μ (S M (M.h0 - hml M μ lam)))))

lemma Vhat_eq (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (i : Fin n) :
    Vhat M n D μ lam i = Tig (SzHat M n D) (SHat M n D) μ lam (wHat M n D μ lam i) := rfl

lemma Vpop_eq (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (i : Fin n) :
    Vpop M n D μ lam i = Tig (Sz M) (S M) μ lam (wPop M n D μ lam i) := rfl

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma resHat_eq (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (i : Fin n) :
    residHat M n D μ lam i • M.ϕ (D i).1 =
      Si M (D i) (M.h0 - hHat M n D μ lam) + resid M (D i) • M.ϕ (D i).1 := by
  unfold residHat resid Si
  rw [outer_apply, ← add_smul]
  congr 1
  rw [inner_sub_right, real_inner_comm (M.ψ (D i).2.1) M.h0,
    real_inner_comm (M.ψ (D i).2.1) (hHat M n D μ lam)]
  ring

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma EnRes_eq (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) :
    EnResPhi M n D μ lam = SHat M n D (M.h0 - hHat M n D μ lam) + EnPhiEps M n D := by
  unfold EnResPhi EnPhiEps SHat
  simp_rw [resHat_eq]
  rw [Finset.sum_add_distrib, smul_add, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply]

variable {κx κz σbar : ℝ}

/-- Lemma F.10, pointwise: the seven-term bound on `‖V̂_i‖`. -/
lemma F10_pt (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {g2 : ℝ} (hg2 : ‖EnPhiEps M n D‖ ≤ g2)
    (i : Fin n) :
    ‖Vhat M n D μ lam i‖ ≤
      kap κx κz * DeltaH M n D μ lam / Real.sqrt (lam * μ) +
      2 * kap κx κz * κx * DeltaH M n D μ lam / (lam * Real.sqrt μ) +
      κz ^ 2 * κx * DeltaH M n D μ lam / (2 * Real.sqrt lam * μ) +
      2 * DeltaH M n D μ lam +
      g2 / lam * (‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) +
      g2 / (2 * Real.sqrt (lam * μ)) * (‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) +
      1 / (2 * Real.sqrt (lam * μ)) * ‖resid M (D i) • M.ϕ (D i).1‖ := by
  have hA' := SzHat_posSym M n D
  have hb' : ∀ d, ⟪SHat M n D d, Rg (SzHat M n D) μ (SHat M n D d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 :=
    bias_of_AM hA' hμ (fun g d => emp_AM M hM n hn D g d)
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  have hg20 : 0 ≤ g2 := (norm_nonneg _).trans hg2
  have hBn := SHat_norm M hM n hn D
  set A' := SzHat M n D
  set B' := SHat M n D
  set R := Rg A' μ
  set Ti := Tig A' B' μ lam
  set Bs := ContinuousLinearMap.adjoint B'
  set ϕi := M.ϕ (D i).1
  set ψi := M.ψ (D i).2.1
  set εi := resid M (D i)
  set Δ := M.h0 - hHat M n D μ lam
  set e0 := EnPhiEps M n D
  set y := R (B' Δ)
  have hDh : DeltaH M n D μ lam = ‖Δ‖ := rfl
  rw [hDh]
  have hw : wHat M n D μ lam i =
      Bs (R (Si M (D i) Δ - B' Δ)) + (outer ψi ϕi y - Bs y) - Bs (R (Szi M (D i) y)) +
        (2 : ℝ) • Bs y + Bs (R (εi • ϕi)) + outer ψi ϕi (R e0) -
        Bs (R (Szi M (D i) (R e0))) := by
    unfold wHat
    rw [resHat_eq, EnRes_eq]
    change Bs (R (Si M (D i) Δ + εi • ϕi)) + outer ψi ϕi (R (B' Δ + e0)) -
      Bs (R (Szi M (D i) (R (B' Δ + e0)))) = _
    simp only [map_add, map_sub, two_smul, y]
    abel
  have hV : Ti (wHat M n D μ lam i) =
      Ti (Bs (R (Si M (D i) Δ - B' Δ))) + Ti (outer ψi ϕi y - Bs y) - Ti (Bs (R (Szi M (D i) y))) +
        Ti ((2 : ℝ) • Bs y) + Ti (Bs (R (εi • ϕi))) + Ti (outer ψi ϕi (R e0)) -
        Ti (Bs (R (Szi M (D i) (R e0)))) := by
    rw [hw]; simp only [map_add, map_sub]
  rw [Vhat_eq, hV]
  refine (norm7 _ _ _ _ _ _ _).trans ?_
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hsm : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hslm : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (by positivity)
  have hy : ‖y‖ ≤ κx * ‖Δ‖ / Real.sqrt μ := Rg_bias hA' hμ hκx hb' Δ
  have hSi : ∀ v, ‖Si M (D i) v‖ ≤ kap κx κz * ‖v‖ := fun v => by
    refine (out_le _ _ _).trans ?_
    unfold kap
    have := mul_le_mul (hM.2.2.2.2.2.2.2.1 (D i).1) (hM.2.2.2.2.2.2.1 (D i).2.1)
      (norm_nonneg _) hκz
    nlinarith [norm_nonneg v]
  have hB'v : ∀ v, ‖B' v‖ ≤ kap κx κz * ‖v‖ := fun v =>
    apply_le_of_opNorm B' (by unfold kap; rw [mul_comm κx]; nlinarith [hBn]) v
  have hBs : ∀ v, ‖Bs v‖ ≤ kap κx κz * ‖v‖ := fun v => by
    refine apply_le_of_opNorm Bs ?_ v
    rw [show ‖Bs‖ = ‖B'‖ from ContinuousLinearMap.adjoint.norm_map _]
    unfold kap; nlinarith [hBn]
  have hout : ∀ v, ‖outer ψi ϕi v‖ ≤ kap κx κz * ‖v‖ := fun v => by
    refine (out_le _ _ _).trans ?_
    unfold kap
    have := mul_le_mul (hM.2.2.2.2.2.2.1 (D i).2.1) (hM.2.2.2.2.2.2.2.1 (D i).1)
      (norm_nonneg _) hκx
    nlinarith [norm_nonneg v]
  have hSzi : ∀ v, ‖Szi M (D i) v‖ ≤ κz ^ 2 * ‖v‖ := fun v => by
    refine (out_le _ _ _).trans ?_
    have h1 := hM.2.2.2.2.2.2.2.1 (D i).1
    have := mul_le_mul h1 h1 (norm_nonneg _) hκz
    nlinarith [norm_nonneg v]
  have hκ : 0 ≤ kap κx κz := by unfold kap; positivity
  -- term 1
  have t1 : ‖Ti (Bs (R (Si M (D i) Δ - B' Δ)))‖ ≤
      kap κx κz * ‖Δ‖ / Real.sqrt (lam * μ) := by
    refine (B3' hA' hμ hlam B' _).trans ?_
    have : ‖Si M (D i) Δ - B' Δ‖ ≤ 2 * (kap κx κz * ‖Δ‖) :=
      (norm_sub_le _ _).trans (by linarith [hSi Δ, hB'v Δ])
    calc ‖Si M (D i) Δ - B' Δ‖ / (2 * Real.sqrt (lam * μ))
        ≤ 2 * (kap κx κz * ‖Δ‖) / (2 * Real.sqrt (lam * μ)) := by gcongr
      _ = _ := by field_simp
  -- term 2
  have t2 : ‖Ti (outer ψi ϕi y - Bs y)‖ ≤
      2 * kap κx κz * κx * ‖Δ‖ / (lam * Real.sqrt μ) := by
    refine (Tig_norm hA' hμ hlam B' _).trans ?_
    have h1 : ‖outer ψi ϕi y - Bs y‖ ≤ 2 * kap κx κz * ‖y‖ :=
      (norm_sub_le _ _).trans (by linarith [hout y, hBs y])
    have h2 : 2 * kap κx κz * ‖y‖ ≤ 2 * kap κx κz * (κx * ‖Δ‖ / Real.sqrt μ) := by gcongr
    calc ‖outer ψi ϕi y - Bs y‖ / lam ≤ 2 * kap κx κz * (κx * ‖Δ‖ / Real.sqrt μ) / lam := by
          gcongr; linarith
      _ = _ := by field_simp
  -- term 3
  have t3 : ‖Ti (Bs (R (Szi M (D i) y)))‖ ≤ κz ^ 2 * κx * ‖Δ‖ / (2 * Real.sqrt lam * μ) := by
    refine (B3' hA' hμ hlam B' _).trans ?_
    have h1 : ‖Szi M (D i) y‖ ≤ κz ^ 2 * (κx * ‖Δ‖ / Real.sqrt μ) :=
      (hSzi y).trans (by gcongr)
    calc ‖Szi M (D i) y‖ / (2 * Real.sqrt (lam * μ))
        ≤ κz ^ 2 * (κx * ‖Δ‖ / Real.sqrt μ) / (2 * Real.sqrt (lam * μ)) := by gcongr
      _ = _ := by
          rw [Real.sqrt_mul hlam.le]
          field_simp
          rw [Real.sq_sqrt hμ.le]
  -- term 4
  have t4 : ‖Ti ((2 : ℝ) • Bs y)‖ ≤ 2 * ‖Δ‖ := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    have : Bs y = Tg A' B' μ Δ := rfl
    rw [this]
    exact mul_le_mul_of_nonneg_left (Tig_Tg hA' hμ hlam B' Δ) (by norm_num)
  -- term 5
  have t5 : ‖Ti (Bs (R (εi • ϕi)))‖ ≤ 1 / (2 * Real.sqrt (lam * μ)) * ‖εi • ϕi‖ := by
    refine (B3' hA' hμ hlam B' _).trans (le_of_eq ?_); ring
  -- term 6
  have t6 : ‖Ti (outer ψi ϕi (R e0))‖ ≤ g2 / lam * (‖ψi‖ * ‖R ϕi‖) := by
    refine (Tig_norm hA' hμ hlam B' _).trans ?_
    have h1 := out_R hA' hμ ψi ϕi e0
    have h2 : ‖ψi‖ * ‖R ϕi‖ * ‖e0‖ ≤ ‖ψi‖ * ‖R ϕi‖ * g2 :=
      mul_le_mul_of_nonneg_left hg2 (by positivity)
    calc ‖outer ψi ϕi (R e0)‖ / lam ≤ ‖ψi‖ * ‖R ϕi‖ * g2 / lam := by gcongr; linarith
      _ = _ := by ring
  -- term 7
  have t7 : ‖Ti (Bs (R (Szi M (D i) (R e0))))‖ ≤
      g2 / (2 * Real.sqrt (lam * μ)) * (‖ϕi‖ * ‖R ϕi‖) := by
    refine (B3' hA' hμ hlam B' _).trans ?_
    have h1 : ‖Szi M (D i) (R e0)‖ ≤ ‖ϕi‖ * ‖R ϕi‖ * g2 :=
      (out_R hA' hμ ϕi ϕi e0).trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
    calc ‖Szi M (D i) (R e0)‖ / (2 * Real.sqrt (lam * μ))
        ≤ ‖ϕi‖ * ‖R ϕi‖ * g2 / (2 * Real.sqrt (lam * μ)) := by gcongr
      _ = _ := by ring
  have e1 : RzHat M n D μ ϕi = R ϕi := rfl
  rw [e1]
  linarith

end Boot

end UniformKIV.F1L

namespace UniformKIV.F1L

lemma norm7b {E : Type*} [NormedAddCommGroup E] (a b c d e f g : E) :
    ‖a + b + c + d - e - f - g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ := by
  have h1 := norm_sub_le (a + b + c + d - e - f) g
  have h2 := norm_sub_le (a + b + c + d - e) f
  have h3 := norm_sub_le (a + b + c + d) e
  have h4 := norm_add_le (a + b + c) d
  have h5 := norm_add_le (a + b) c
  have h6 := norm_add_le a b
  linarith

lemma norm3 {E : Type*} [NormedAddCommGroup E] (a b c : E) :
    ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have h1 := norm_sub_le (a - b) c
  have h2 := norm_sub_le a b
  linarith

section Boot2

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

/-- Lemma F.11. -/
lemma F11 (hM : Standing M κx κz σbar) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {g1 dz : ℝ}
    (hg1 : ‖SHat M n D - S M‖ ≤ g1) (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ dz) (u : Hz) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (Sstar M (Rz M μ u) - SHatStar M n D (RzHat M n D μ u))‖
      ≤ g1 / lam * ‖Rz M μ u‖ + dz / Real.sqrt (lam * μ) * ‖u‖ := by
  have hA := Sz_posSym M hM
  have hA' := SzHat_posSym M n D
  set A := Sz M
  set A' := SzHat M n D
  set B' := SHat M n D
  set R := Rg A μ
  set R' := Rg A' μ
  have hdz0 : 0 ≤ dz := (norm_nonneg _).trans hdz
  show ‖Tig A' B' μ lam (Sstar M (R u) - SHatStar M n D (R' u))‖ ≤
    g1 / lam * ‖R u‖ + dz / Real.sqrt (lam * μ) * ‖u‖
  have e1 : R u - R' u = R' ((A' - A) (R u)) := Rg_sub hA' hμ hA u
  have e : Sstar M (R u) - SHatStar M n D (R' u) =
      ContinuousLinearMap.adjoint (S M - B') (R u) +
        ContinuousLinearMap.adjoint B' (R' ((A' - A) (R u))) := by
    rw [← e1, map_sub, ContinuousLinearMap.sub_apply, map_sub]
    show ContinuousLinearMap.adjoint (S M) (R u) - ContinuousLinearMap.adjoint B' (R' u) = _
    abel
  rw [e, map_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Tig_norm hA' hμ hlam B' _).trans ?_
    have h1 : ‖ContinuousLinearMap.adjoint (S M - B') (R u)‖ ≤ g1 * ‖R u‖ := by
      refine apply_le_of_opNorm _ ?_ _
      rw [ContinuousLinearMap.adjoint.norm_map, norm_sub_rev]; exact hg1
    calc ‖ContinuousLinearMap.adjoint (S M - B') (R u)‖ / lam ≤ g1 * ‖R u‖ / lam := by gcongr
      _ = _ := by ring
  · refine (B3' hA' hμ hlam B' _).trans ?_
    have h1 : ‖(A' - A) (R u)‖ ≤ dz * ‖u‖ :=
      swap_norm (Rg_sym hA hμ) (PosSym.sub_sym hA hA') hdz u
    have hs : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (by positivity)
    calc ‖(A' - A) (R u)‖ / (2 * Real.sqrt (lam * μ)) ≤ dz * ‖u‖ / (2 * Real.sqrt (lam * μ)) := by
          gcongr
      _ ≤ dz * ‖u‖ / Real.sqrt (lam * μ) := by
          apply div_le_div_of_nonneg_left (by positivity) hs; linarith
      _ = _ := by ring

end Boot2

end UniformKIV.F1L

namespace UniformKIV.F1L

lemma div_sqrt_aux {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (a : ℝ) :
    a / Real.sqrt μ / (2 * Real.sqrt (lam * μ)) = a / (2 * Real.sqrt lam * μ) := by
  rw [Real.sqrt_mul hlam.le, div_div]
  congr 1
  rw [show Real.sqrt μ * (2 * (Real.sqrt lam * Real.sqrt μ)) =
    2 * Real.sqrt lam * (Real.sqrt μ * Real.sqrt μ) by ring, Real.mul_self_sqrt hμ.le]

section Boot3

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

lemma Si_norm (hM : Standing M κx κz σbar) (o : 𝒵 × 𝒳 × ℝ) (w : Hx) :
    ‖Si M o w‖ ≤ kap κx κz * ‖w‖ := by
  have hψ : ‖M.ψ o.2.1‖ ≤ κx := hM.2.2.2.2.2.2.1 _
  have hϕ : ‖M.ϕ o.1‖ ≤ κz := hM.2.2.2.2.2.2.2.1 _
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  refine (out_le _ _ _).trans ?_
  calc ‖M.ϕ o.1‖ * ‖M.ψ o.2.1‖ * ‖w‖ ≤ κz * κx * ‖w‖ := by gcongr
    _ = kap κx κz * ‖w‖ := by unfold kap; ring

lemma outer_psi_norm (hM : Standing M κx κz σbar) (o : 𝒵 × 𝒳 × ℝ) (w : Hz) :
    ‖outer (M.ψ o.2.1) (M.ϕ o.1) w‖ ≤ kap κx κz * ‖w‖ := by
  have hψ : ‖M.ψ o.2.1‖ ≤ κx := hM.2.2.2.2.2.2.1 _
  have hϕ : ‖M.ϕ o.1‖ ≤ κz := hM.2.2.2.2.2.2.2.1 _
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  refine (out_le _ _ _).trans ?_
  calc ‖M.ψ o.2.1‖ * ‖M.ϕ o.1‖ * ‖w‖ ≤ κx * κz * ‖w‖ := by gcongr
    _ = kap κx κz * ‖w‖ := by unfold kap; ring

lemma Szi_norm (hM : Standing M κx κz σbar) (o : 𝒵 × 𝒳 × ℝ) (w : Hz) :
    ‖Szi M o w‖ ≤ κz ^ 2 * ‖w‖ := by
  have hϕ : ‖M.ϕ o.1‖ ≤ κz := hM.2.2.2.2.2.2.2.1 _
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  refine (out_le _ _ _).trans ?_
  calc ‖M.ϕ o.1‖ * ‖M.ϕ o.1‖ * ‖w‖ ≤ κz * κz * ‖w‖ := by gcongr
    _ = κz ^ 2 * ‖w‖ := by ring

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma Sd_En (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) :
    S M (M.h0 - hml M μ lam) - EnResPhi M n D μ lam =
      (S M - SHat M n D) (M.h0 - hml M μ lam) - SHat M n D (hml M μ lam - hHat M n D μ lam) -
        EnPhiEps M n D := by
  rw [EnRes_eq]
  simp only [ContinuousLinearMap.sub_apply, map_sub]; abel

variable (hM : Standing M κx κz σbar) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ)
  {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
include hM hμ hlam

lemma F12_A {g1 dz : ℝ} (hg1 : ‖SHat M n D - S M‖ ≤ g1)
    (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ dz) (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam
        (Sstar M (Rz M μ (((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1)) -
          SHatStar M n D (RzHat M n D μ
            (((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1)))‖ ≤
      g1 * biasNorm M μ lam / lam * (‖M.ψ (D i).2.1‖ * ‖Rz M μ (M.ϕ (D i).1)‖) +
      g1 / lam * ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖ +
      dz * kap κx κz * biasNorm M μ lam / Real.sqrt (lam * μ) +
      dz / Real.sqrt (lam * μ) * ‖resid M (D i) • M.ϕ (D i).1‖ := by
  have hg10 : 0 ≤ g1 := (norm_nonneg _).trans hg1
  have hdz0 : 0 ≤ dz := (norm_nonneg _).trans hdz
  set u := ((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1
  have h0 := F11 M hM n D hμ hlam hg1 hdz u
  have hu : u = Si M (D i) (M.h0 - hml M μ lam) + resid M (D i) • M.ϕ (D i).1 := by
    simp only [u, Si, resid]
    rw [outer_apply, ← add_smul]; congr 1
    rw [inner_sub_right, real_inner_comm (M.ψ (D i).2.1) M.h0,
      real_inner_comm (M.ψ (D i).2.1) (hml M μ lam)]; ring
  have hRu : ‖Rz M μ u‖ ≤ biasNorm M μ lam * (‖M.ψ (D i).2.1‖ * ‖Rz M μ (M.ϕ (D i).1)‖) +
      ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖ := by
    rw [hu, map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    simp only [Si]; rw [outer_apply, map_smul, norm_smul, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (M.ψ (D i).2.1) (M.h0 - hml M μ lam)
    calc |⟪M.ψ (D i).2.1, M.h0 - hml M μ lam⟫_ℝ| * ‖Rz M μ (M.ϕ (D i).1)‖
        ≤ ‖M.ψ (D i).2.1‖ * ‖M.h0 - hml M μ lam‖ * ‖Rz M μ (M.ϕ (D i).1)‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by unfold biasNorm; ring
  have hun : ‖u‖ ≤ kap κx κz * biasNorm M μ lam + ‖resid M (D i) • M.ϕ (D i).1‖ := by
    rw [hu]; exact (norm_add_le _ _).trans (add_le_add (Si_norm M hM _ _) le_rfl)
  calc _ ≤ g1 / lam * ‖Rz M μ u‖ + dz / Real.sqrt (lam * μ) * ‖u‖ := h0
    _ ≤ g1 / lam * (biasNorm M μ lam * (‖M.ψ (D i).2.1‖ * ‖Rz M μ (M.ϕ (D i).1)‖) +
          ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖) +
        dz / Real.sqrt (lam * μ) * (kap κx κz * biasNorm M μ lam +
          ‖resid M (D i) • M.ϕ (D i).1‖) := by gcongr
    _ = _ := by ring

lemma F12_B (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (SHatStar M n D (RzHat M n D μ
        ((⟪hHat M n D μ lam, M.ψ (D i).2.1⟫_ℝ - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) •
          M.ϕ (D i).1)))‖ ≤
      kap κx κz * DeltaHml M n D μ lam / (2 * Real.sqrt (lam * μ)) := by
  have hA' := SzHat_posSym M n D
  have hψ : ‖M.ψ (D i).2.1‖ ≤ κx := hM.2.2.2.2.2.2.1 _
  have hϕ : ‖M.ϕ (D i).1‖ ≤ κz := hM.2.2.2.2.2.2.2.1 _
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  refine (B3' hA' hμ hlam (SHat M n D) _).trans ?_
  set c := ⟪hHat M n D μ lam, M.ψ (D i).2.1⟫_ℝ - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ
  have hc : |c| ≤ DeltaHml M n D μ lam * κx := by
    have : c = -⟪hml M μ lam - hHat M n D μ lam, M.ψ (D i).2.1⟫_ℝ := by
      simp only [c, inner_sub_left]; ring
    rw [this, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hψ (norm_nonneg _))
  have h1 : ‖c • M.ϕ (D i).1‖ ≤ kap κx κz * DeltaHml M n D μ lam := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |c| * ‖M.ϕ (D i).1‖ ≤ DeltaHml M n D μ lam * κx * κz :=
          mul_le_mul hc hϕ (norm_nonneg _) (mul_nonneg (norm_nonneg _) hκx)
      _ = _ := by unfold kap; ring
  gcongr

lemma F12_C {dPz : ℝ}
    (hdPz : ∀ u : Hz, ‖(SzHat M n D - Sz M) (Rz M μ u)‖ ≤ dPz * Real.sqrt ⟪u, Rz M μ u⟫_ℝ)
    (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (outer (M.ψ (D i).2.1) (M.ϕ (D i).1)
        (RzHat M n D μ ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam))))))‖ ≤
      dPz * projBias M μ lam / lam *
        (‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) := by
  have hA' := SzHat_posSym M n D
  refine (Tig_norm hA' hμ hlam (SHat M n D) _).trans ?_
  have h1 := (out_R hA' hμ (M.ψ (D i).2.1) (M.ϕ (D i).1)
    ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam))))).trans
    (mul_le_mul_of_nonneg_left (hdPz (S M (M.h0 - hml M μ lam))) (by positivity))
  calc _ ≤ ‖M.ψ (D i).2.1‖ * ‖Rg (SzHat M n D) μ (M.ϕ (D i).1)‖ *
        (dPz * Real.sqrt ⟪S M (M.h0 - hml M μ lam), Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ) /
          lam := by gcongr; exact h1
    _ = _ := by
        have eR : RzHat M n D μ (M.ϕ (D i).1) = Rg (SzHat M n D) μ (M.ϕ (D i).1) := rfl
        rw [eR]; unfold projBias; ring

lemma F12_D (hn : 1 ≤ n) {g1 g2 : ℝ} (hg1 : ‖SHat M n D - S M‖ ≤ g1)
    (hg2 : ‖EnPhiEps M n D‖ ≤ g2) (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (outer (M.ψ (D i).2.1) (M.ϕ (D i).1)
        (RzHat M n D μ (S M (M.h0 - hml M μ lam) - EnResPhi M n D μ lam)))‖ ≤
      g1 * biasNorm M μ lam / lam * (‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) +
      kap κx κz * κx * DeltaHml M n D μ lam / (lam * Real.sqrt μ) +
      g2 / lam * (‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) := by
  have hA' := SzHat_posSym M n D
  have hb' : ∀ d, ⟪SHat M n D d, Rg (SzHat M n D) μ (SHat M n D d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 :=
    bias_of_AM hA' hμ (fun g d => emp_AM M hM n hn D g d)
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  have hκ : 0 ≤ kap κx κz := by unfold kap; have := hM.2.2.2.2.1; positivity
  refine (Tig_norm hA' hμ hlam (SHat M n D) _).trans ?_
  set ψi := M.ψ (D i).2.1
  set ϕi := M.ϕ (D i).1
  set R' := RzHat M n D μ
  set pRh := ‖ψi‖ * ‖R' ϕi‖
  rw [Sd_En]
  set X := (S M - SHat M n D) (M.h0 - hml M μ lam)
  set Y := SHat M n D (hml M μ lam - hHat M n D μ lam)
  set Z := EnPhiEps M n D
  simp only [map_sub]
  have h1 : ‖outer ψi ϕi (R' ((S M - SHat M n D) (M.h0 - hml M μ lam)))‖ ≤
      pRh * (g1 * biasNorm M μ lam) :=
    (out_R hA' hμ ψi ϕi _).trans (mul_le_mul_of_nonneg_left
      (apply_le_of_opNorm _ (by rw [norm_sub_rev]; exact hg1) _) (by positivity))
  have h2 : ‖outer ψi ϕi (R' (SHat M n D (hml M μ lam - hHat M n D μ lam)))‖ ≤
      kap κx κz * (κx * DeltaHml M n D μ lam / Real.sqrt μ) :=
    (outer_psi_norm M hM (D i) _).trans
      (mul_le_mul_of_nonneg_left (Rg_bias hA' hμ hκx hb' _) hκ)
  have h3 : ‖outer ψi ϕi (R' (EnPhiEps M n D))‖ ≤ pRh * g2 :=
    (out_R hA' hμ ψi ϕi _).trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
  have h4 := norm3 (outer ψi ϕi (R' ((S M - SHat M n D) (M.h0 - hml M μ lam))))
    (outer ψi ϕi (R' (SHat M n D (hml M μ lam - hHat M n D μ lam))))
    (outer ψi ϕi (R' (EnPhiEps M n D)))
  have hsm : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  calc _ ≤ (pRh * (g1 * biasNorm M μ lam) + kap κx κz * (κx * DeltaHml M n D μ lam /
        Real.sqrt μ) + pRh * g2) / lam := by gcongr; linarith
    _ = _ := by field_simp

lemma F12_E {g1 dz : ℝ} (hg1 : ‖SHat M n D - S M‖ ≤ g1)
    (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ dz) (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam
        (Sstar M (Rz M μ (Szi M (D i) (Rz M μ (S M (M.h0 - hml M μ lam))))) -
          SHatStar M n D (RzHat M n D μ (Szi M (D i) (Rz M μ (S M (M.h0 - hml M μ lam))))))‖ ≤
      g1 * projBias M μ lam / (lam * μ) *
        (‖M.ϕ (D i).1‖ * Real.sqrt ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ) +
      dz * projBias M μ lam / Real.sqrt (lam * μ) *
        (‖M.ϕ (D i).1‖ * Real.sqrt ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ) := by
  have hA := Sz_posSym M hM
  have hg10 : 0 ≤ g1 := (norm_nonneg _).trans hg1
  have hdz0 : 0 ≤ dz := (norm_nonneg _).trans hdz
  set R := Rz M μ
  set ϕi := M.ϕ (D i).1
  set Sd := S M (M.h0 - hml M μ lam)
  set u' := Szi M (D i) (R Sd)
  have h0 := F11 M hM n D hμ hlam hg1 hdz u'
  have hRsym : ∀ a b, ⟪R a, b⟫_ℝ = ⟪a, R b⟫_ℝ := Rg_sym hA hμ
  have hq0 : 0 ≤ ⟪ϕi, R ϕi⟫_ℝ := by rw [real_inner_comm]; exact Rg_pos hA hμ ϕi
  have hv : projBias M μ lam = Real.sqrt ⟪Sd, R Sd⟫_ℝ := rfl
  rw [hv]
  set v := Real.sqrt ⟪Sd, R Sd⟫_ℝ
  set zR := ‖ϕi‖ * Real.sqrt ⟪ϕi, R ϕi⟫_ℝ
  have hcs : |⟪ϕi, R Sd⟫_ℝ| ≤ Real.sqrt ⟪ϕi, R ϕi⟫_ℝ * v := by
    have h1 := cs_pos R (Rg_pos hA hμ) hRsym ϕi Sd
    rw [hRsym ϕi Sd, real_inner_comm ϕi (R ϕi), real_inner_comm Sd (R Sd)] at h1
    rw [← Real.sqrt_mul hq0]
    exact Real.abs_le_sqrt h1
  have hu' : u' = ⟪ϕi, R Sd⟫_ℝ • ϕi := by simp only [u', Szi]; rw [outer_apply]
  have hn1 : ‖u'‖ ≤ zR * v := by
    rw [hu', norm_smul, Real.norm_eq_abs]
    calc |⟪ϕi, R Sd⟫_ℝ| * ‖ϕi‖ ≤ Real.sqrt ⟪ϕi, R ϕi⟫_ℝ * v * ‖ϕi‖ :=
          mul_le_mul_of_nonneg_right hcs (norm_nonneg _)
      _ = zR * v := by simp only [zR]; ring
  have hn2 : ‖R u'‖ ≤ zR * v / μ := by
    rw [hu', map_smul, norm_smul, Real.norm_eq_abs]
    have hRp : ‖R ϕi‖ ≤ ‖ϕi‖ / μ := Rg_norm hA hμ ϕi
    calc |⟪ϕi, R Sd⟫_ℝ| * ‖R ϕi‖ ≤ Real.sqrt ⟪ϕi, R ϕi⟫_ℝ * v * (‖ϕi‖ / μ) :=
          mul_le_mul hcs hRp (norm_nonneg _) (by positivity)
      _ = zR * v / μ := by simp only [zR]; ring
  calc _ ≤ g1 / lam * ‖R u'‖ + dz / Real.sqrt (lam * μ) * ‖u'‖ := h0
    _ ≤ g1 / lam * (zR * v / μ) + dz / Real.sqrt (lam * μ) * (zR * v) := by gcongr
    _ = _ := by field_simp

lemma F12_F {dPz : ℝ}
    (hdPz : ∀ u : Hz, ‖(SzHat M n D - Sz M) (Rz M μ u)‖ ≤ dPz * Real.sqrt ⟪u, Rz M μ u⟫_ℝ)
    (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (SHatStar M n D (RzHat M n D μ (Szi M (D i)
        (RzHat M n D μ ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam))))))))‖ ≤
      dPz * projBias M μ lam / (2 * Real.sqrt (lam * μ)) *
        (‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) := by
  have hA' := SzHat_posSym M n D
  refine (B3' hA' hμ hlam (SHat M n D) _).trans ?_
  have h1 := (out_R hA' hμ (M.ϕ (D i).1) (M.ϕ (D i).1)
    ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam))))).trans
    (mul_le_mul_of_nonneg_left (hdPz (S M (M.h0 - hml M μ lam))) (by positivity))
  have hslm : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (by positivity)
  calc _ ≤ ‖M.ϕ (D i).1‖ * ‖Rg (SzHat M n D) μ (M.ϕ (D i).1)‖ *
        (dPz * Real.sqrt ⟪S M (M.h0 - hml M μ lam), Rz M μ (S M (M.h0 - hml M μ lam))⟫_ℝ) /
          (2 * Real.sqrt (lam * μ)) := by gcongr; exact h1
    _ = _ := by
        have eR : RzHat M n D μ (M.ϕ (D i).1) = Rg (SzHat M n D) μ (M.ϕ (D i).1) := rfl
        rw [eR]; unfold projBias; ring

lemma F12_G (hn : 1 ≤ n) {g1 g2 : ℝ} (hg1 : ‖SHat M n D - S M‖ ≤ g1)
    (hg2 : ‖EnPhiEps M n D‖ ≤ g2) (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (SHatStar M n D (RzHat M n D μ (Szi M (D i)
        (RzHat M n D μ (S M (M.h0 - hml M μ lam) - EnResPhi M n D μ lam)))))‖ ≤
      g1 * biasNorm M μ lam / (2 * Real.sqrt (lam * μ)) *
        (‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) +
      κz ^ 2 * κx * DeltaHml M n D μ lam / (2 * Real.sqrt lam * μ) +
      g2 / (2 * Real.sqrt (lam * μ)) * (‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) := by
  have hA' := SzHat_posSym M n D
  have hb' : ∀ d, ⟪SHat M n D d, Rg (SzHat M n D) μ (SHat M n D d)⟫_ℝ ≤ κx ^ 2 * ‖d‖ ^ 2 :=
    bias_of_AM hA' hμ (fun g d => emp_AM M hM n hn D g d)
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  refine (B3' hA' hμ hlam (SHat M n D) _).trans ?_
  set ϕi := M.ϕ (D i).1
  set R' := RzHat M n D μ
  set zRh := ‖ϕi‖ * ‖R' ϕi‖
  rw [Sd_En]
  set X := (S M - SHat M n D) (M.h0 - hml M μ lam)
  set Y := SHat M n D (hml M μ lam - hHat M n D μ lam)
  set Z := EnPhiEps M n D
  simp only [map_sub]
  have h1 : ‖Szi M (D i) (R' ((S M - SHat M n D) (M.h0 - hml M μ lam)))‖ ≤
      zRh * (g1 * biasNorm M μ lam) :=
    (out_R hA' hμ ϕi ϕi _).trans (mul_le_mul_of_nonneg_left
      (apply_le_of_opNorm _ (by rw [norm_sub_rev]; exact hg1) _) (by positivity))
  have h2 : ‖Szi M (D i) (R' (SHat M n D (hml M μ lam - hHat M n D μ lam)))‖ ≤
      κz ^ 2 * (κx * DeltaHml M n D μ lam / Real.sqrt μ) :=
    (Szi_norm M hM (D i) _).trans
      (mul_le_mul_of_nonneg_left (Rg_bias hA' hμ hκx hb' _) (by positivity))
  have h3 : ‖Szi M (D i) (R' (EnPhiEps M n D))‖ ≤ zRh * g2 :=
    (out_R hA' hμ ϕi ϕi _).trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
  have h4 := norm3 (Szi M (D i) (R' ((S M - SHat M n D) (M.h0 - hml M μ lam))))
    (Szi M (D i) (R' (SHat M n D (hml M μ lam - hHat M n D μ lam))))
    (Szi M (D i) (R' (EnPhiEps M n D)))
  have hsm : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  calc _ ≤ (zRh * (g1 * biasNorm M μ lam) + κz ^ 2 * (κx * DeltaHml M n D μ lam /
        Real.sqrt μ) + zRh * g2) / (2 * Real.sqrt (lam * μ)) := by gcongr; linarith
    _ = _ := by
        rw [add_div, add_div, show κz ^ 2 * (κx * DeltaHml M n D μ lam / Real.sqrt μ) =
          κz ^ 2 * κx * DeltaHml M n D μ lam / Real.sqrt μ by ring, div_sqrt_aux hμ hlam]
        ring

end Boot3

end UniformKIV.F1L

namespace UniformKIV.F1L

section Boot4

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

/-- The decomposition of `w_i - ŵ_i` into the seven groups (A)–(G) of Lemma F.12. -/
lemma F12_dec (hM : Standing M κx κz σbar) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) {μ : ℝ}
    (hμ : 0 < μ) (lam : ℝ) (i : Fin n) :
    wPop M n D μ lam i - wHat M n D μ lam i =
      (Sstar M (Rz M μ (((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1)) -
          SHatStar M n D (RzHat M n D μ
            (((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1))) +
      SHatStar M n D (RzHat M n D μ
        ((⟪hHat M n D μ lam, M.ψ (D i).2.1⟫_ℝ - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) •
          M.ϕ (D i).1)) +
      outer (M.ψ (D i).2.1) (M.ϕ (D i).1)
        (RzHat M n D μ ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam))))) +
      outer (M.ψ (D i).2.1) (M.ϕ (D i).1)
        (RzHat M n D μ (S M (M.h0 - hml M μ lam) - EnResPhi M n D μ lam)) -
      (Sstar M (Rz M μ (Szi M (D i) (Rz M μ (S M (M.h0 - hml M μ lam))))) -
          SHatStar M n D (RzHat M n D μ (Szi M (D i) (Rz M μ (S M (M.h0 - hml M μ lam)))))) -
      SHatStar M n D (RzHat M n D μ (Szi M (D i)
        (RzHat M n D μ ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam))))))) -
      SHatStar M n D (RzHat M n D μ (Szi M (D i)
        (RzHat M n D μ (S M (M.h0 - hml M μ lam) - EnResPhi M n D μ lam)))) := by
  have hA := Sz_posSym M hM
  have hA' := SzHat_posSym M n D
  have hz : RzHat M n D μ ((SzHat M n D - Sz M) (Rz M μ (S M (M.h0 - hml M μ lam)))) =
      Rz M μ (S M (M.h0 - hml M μ lam)) - RzHat M n D μ (S M (M.h0 - hml M μ lam)) :=
    (Rg_sub hA' hμ hA _).symm
  have hres : residHat M n D μ lam i • M.ϕ (D i).1 =
      ((D i).2.2 - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) • M.ϕ (D i).1 -
        (⟪hHat M n D μ lam, M.ψ (D i).2.1⟫_ℝ - ⟪hml M μ lam, M.ψ (D i).2.1⟫_ℝ) •
          M.ϕ (D i).1 := by
    rw [← sub_smul]; congr 1; unfold residHat; ring
  unfold wPop wHat
  rw [hres, hz]
  simp only [map_sub]
  abel

lemma F12_pt (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) {g1 g2 dz dPz : ℝ}
    (hg1 : ‖SHat M n D - S M‖ ≤ g1) (hg2 : ‖EnPhiEps M n D‖ ≤ g2)
    (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ dz)
    (hdPz : ∀ u : Hz, ‖(SzHat M n D - Sz M) (Rz M μ u)‖ ≤ dPz * Real.sqrt ⟪u, Rz M μ u⟫_ℝ)
    (i : Fin n) :
    ‖Tig (SzHat M n D) (SHat M n D) μ lam (wPop M n D μ lam i - wHat M n D μ lam i)‖ ≤
      dz * kap κx κz * biasNorm M μ lam / Real.sqrt (lam * μ) +
      kap κx κz * DeltaHml M n D μ lam / (2 * Real.sqrt (lam * μ)) +
      kap κx κz * κx * DeltaHml M n D μ lam / (lam * Real.sqrt μ) +
      κz ^ 2 * κx * DeltaHml M n D μ lam / (2 * Real.sqrt lam * μ) +
      g1 * biasNorm M μ lam / lam * (‖M.ψ (D i).2.1‖ * ‖Rz M μ (M.ϕ (D i).1)‖) +
      g1 / lam * ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖ +
      dz / Real.sqrt (lam * μ) * ‖resid M (D i) • M.ϕ (D i).1‖ +
      (dPz * projBias M μ lam / lam + g1 * biasNorm M μ lam / lam + g2 / lam) *
        (‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) +
      (g1 * projBias M μ lam / (lam * μ) + dz * projBias M μ lam / Real.sqrt (lam * μ)) *
        (‖M.ϕ (D i).1‖ * Real.sqrt ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ) +
      (dPz * projBias M μ lam / (2 * Real.sqrt (lam * μ)) +
          g1 * biasNorm M μ lam / (2 * Real.sqrt (lam * μ)) +
          g2 / (2 * Real.sqrt (lam * μ))) *
        (‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖) := by
  rw [F12_dec M hM n D hμ lam i]
  set T := Tig (SzHat M n D) (SHat M n D) μ lam
  have hV : ∀ a b c d e f g : Hx, T (a + b + c + d - e - f - g) =
      T a + T b + T c + T d - T e - T f - T g := by
    intro a b c d e f g; simp only [map_add, map_sub]
  rw [hV]
  refine (norm7b _ _ _ _ _ _ _).trans ?_
  have tA := F12_A M hM n D hμ hlam hg1 hdz i
  have tB := F12_B M hM n D hμ hlam i
  have tC := F12_C M hM n D hμ hlam hdPz i
  have tD := F12_D M hM n D hμ hlam hn hg1 hg2 i
  have tE := F12_E M hM n D hμ hlam hg1 hdz i
  have tF := F12_F M hM n D hμ hlam hdPz i
  have tG := F12_G M hM n D hμ hlam hn hg1 hg2 i
  linarith

end Boot4

/-! ### rms bookkeeping -/

section RmsAux

variable {n : ℕ}

lemma rms_peel (a f : Fin n → ℝ) {c X : ℝ} (hc : 0 ≤ c) (h : rms a ≤ X) :
    rms (fun i => a i + c * f i) ≤ X + c * rms f := by
  refine (rms_add a (fun i => c * f i)).trans ?_
  rw [rms_cmul, abs_of_nonneg hc]; linarith

lemma rms_base (hn : 1 ≤ n) {K : ℝ} (hK : 0 ≤ K) : rms (fun _ : Fin n => K) ≤ K := by
  rw [rms_const hn, abs_of_nonneg hK]

lemma sqrt_add_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + b ≤ Real.sqrt (2 * a + 2 * b ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  have h1 := Real.sq_sqrt ha
  nlinarith [sq_nonneg (Real.sqrt a - b), Real.sqrt_nonneg a]

end RmsAux

end UniformKIV.F1L

namespace UniformKIV.F1L

lemma lfun_pos {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) : 0 < lfun η := by
  unfold lfun
  apply Real.log_pos
  rw [lt_div_iff₀ hη0]; linarith

section Boot5

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ)

/-- The bracket multiplying `2 δ_B √14` in Theorem F.1 (from Lemma F.10). -/
noncomputable def S1F (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam η : ℝ) : ℝ :=
  kap κx κz * DeltaH M n D μ lam / Real.sqrt (lam * μ) +
    2 * kap κx κz * κx * DeltaH M n D μ lam / (lam * Real.sqrt μ) +
    κz ^ 2 * κx * DeltaH M n D μ lam / (2 * Real.sqrt lam * μ) +
    2 * DeltaH M n D μ lam +
    gt2 κz σbar n η / lam * Real.sqrt (deltaPPmu M κx κz n μ η) +
    gt2 κz σbar n η / (2 * Real.sqrt (lam * μ)) * Real.sqrt (deltaPmu M κz n μ η) +
    1 / (2 * Real.sqrt (lam * μ)) * Real.sqrt (gammaP κz σbar n η)

/-- The bracket multiplying `√(60(1+4δ_B²))` in Theorem F.1 (from Lemma F.12). -/
noncomputable def S2F (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam η : ℝ) : ℝ :=
  deltaZ M κz n μ η * kap κx κz * biasNorm M μ lam / Real.sqrt (lam * μ) +
    kap κx κz * DeltaHml M n D μ lam / (2 * Real.sqrt (lam * μ)) +
    kap κx κz * κx * DeltaHml M n D μ lam / (lam * Real.sqrt μ) +
    κz ^ 2 * κx * DeltaHml M n D μ lam / (2 * Real.sqrt lam * μ) +
    gt1 κx κz n η * biasNorm M μ lam / lam * Real.sqrt (deltaPPPmu M κx κz n μ η) +
    gt1 κx κz n η / lam * Real.sqrt (gammaPP M κz σbar n μ η) +
    deltaZ M κz n μ η / Real.sqrt (lam * μ) * Real.sqrt (gammaP κz σbar n η) +
    (deltaPz M κz n μ η * projBias M μ lam / lam + gt1 κx κz n η * biasNorm M μ lam / lam +
        gt2 κz σbar n η / lam) * Real.sqrt (deltaPPmu M κx κz n μ η) +
    (gt1 κx κz n η * projBias M μ lam / (lam * μ) +
        deltaZ M κz n μ η * projBias M μ lam / Real.sqrt (lam * μ)) *
      Real.sqrt (deltaPPPPmu M κz n μ η) +
    (deltaPz M κz n μ η * projBias M μ lam / (2 * Real.sqrt (lam * μ)) +
        gt1 κx κz n η * biasNorm M μ lam / (2 * Real.sqrt (lam * μ)) +
        gt2 κz σbar n η / (2 * Real.sqrt (lam * μ))) * Real.sqrt (deltaPmu M κz n μ η)

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
lemma boundF1_eq (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (η : ℝ) :
    boundF1 M κx κz σbar n D μ lam η =
      Ceta η * (2 * (3 * deltaOp M κx κz n μ lam η) * Real.sqrt 14 *
          S1F M κx κz σbar n D μ lam η +
        Real.sqrt (60 * (1 + 4 * (3 * deltaOp M κx κz n μ lam η) ^ 2)) *
          S2F M κx κz σbar n D μ lam η) := by
  simp only [boundF1, S1F, S2F]
  have hr : μ ^ (-(1 : ℝ) / 2) = (Real.sqrt μ)⁻¹ := by
    rw [neg_div, Real.rpow_neg hμ.le, Real.sqrt_eq_rpow]
  rw [hr, Real.sqrt_mul hlam.le]
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hμs : μ = Real.sqrt μ ^ 2 := (Real.sq_sqrt hμ.le).symm
  generalize Real.sqrt μ = s at hsμ hμs ⊢
  generalize Real.sqrt lam = t at hsl ⊢
  generalize Real.sqrt 14 = r14
  generalize Real.sqrt (60 * (1 + 4 * (3 * deltaOp M κx κz n μ lam η) ^ 2)) = c60
  generalize Real.sqrt (deltaPmu M κz n μ η) = a1
  generalize Real.sqrt (deltaPPmu M κx κz n μ η) = a2
  generalize Real.sqrt (deltaPPPmu M κx κz n μ η) = a3
  generalize Real.sqrt (deltaPPPPmu M κz n μ η) = a4
  generalize Real.sqrt (gammaP κz σbar n η) = a5
  generalize Real.sqrt (gammaPP M κz σbar n μ η) = a6
  generalize deltaOp M κx κz n μ lam η = δ
  generalize gt1 κx κz n η = g1
  generalize gt2 κz σbar n η = g2
  generalize deltaZ M κz n μ η = dz
  generalize deltaPz M κz n μ η = dPz
  generalize biasNorm M μ lam = b
  generalize projBias M μ lam = v
  generalize DeltaH M n D μ lam = Dh
  generalize DeltaHml M n D μ lam = Dl
  generalize Ceta η = C
  generalize kap κx κz = κ
  subst hμs
  field_simp
  ring

end Boot5

end UniformKIV.F1L

namespace UniformKIV.F1L

section RmsLin

variable {n : ℕ}

lemma rms_lin3 (hn : 1 ≤ n) {F f1 f2 f3 : Fin n → ℝ} {K c1 c2 c3 : ℝ} (hK : 0 ≤ K)
    (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3)
    (h : ∀ i, |F i| ≤ K + c1 * f1 i + c2 * f2 i + c3 * f3 i) :
    rms F ≤ K + c1 * rms f1 + c2 * rms f2 + c3 * rms f3 := by
  refine (rms_mono h).trans ?_
  refine rms_peel (fun i => K + c1 * f1 i + c2 * f2 i) f3 h3 ?_
  refine rms_peel (fun i => K + c1 * f1 i) f2 h2 ?_
  exact rms_peel (fun _ => K) f1 h1 (rms_base hn hK)

lemma rms_lin6 (hn : 1 ≤ n) {F f1 f2 f3 f4 f5 f6 : Fin n → ℝ} {K c1 c2 c3 c4 c5 c6 : ℝ}
    (hK : 0 ≤ K) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5)
    (h6 : 0 ≤ c6)
    (h : ∀ i, |F i| ≤ K + c1 * f1 i + c2 * f2 i + c3 * f3 i + c4 * f4 i + c5 * f5 i +
      c6 * f6 i) :
    rms F ≤ K + c1 * rms f1 + c2 * rms f2 + c3 * rms f3 + c4 * rms f4 + c5 * rms f5 +
      c6 * rms f6 := by
  refine (rms_mono h).trans ?_
  refine rms_peel (fun i => K + c1 * f1 i + c2 * f2 i + c3 * f3 i + c4 * f4 i + c5 * f5 i)
    f6 h6 ?_
  refine rms_peel (fun i => K + c1 * f1 i + c2 * f2 i + c3 * f3 i + c4 * f4 i) f5 h5 ?_
  refine rms_peel (fun i => K + c1 * f1 i + c2 * f2 i + c3 * f3 i) f4 h4 ?_
  refine rms_peel (fun i => K + c1 * f1 i + c2 * f2 i) f3 h3 ?_
  refine rms_peel (fun i => K + c1 * f1 i) f2 h2 ?_
  exact rms_peel (fun _ => K) f1 h1 (rms_base hn hK)

/-- If `0 ≤ f_i ≤ g_i + K` then `rms f ≤ rms g + K`. -/
lemma rms_shift (hn : 1 ≤ n) {f g : Fin n → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + K) : rms f ≤ rms g + K := by
  refine (rms_mono (g := fun i => g i + K) fun i => by
    rw [abs_of_nonneg (hf i)]; exact h i).trans ?_
  refine (rms_add g (fun _ => K)).trans ?_
  rw [rms_const hn, abs_of_nonneg hK]

end RmsLin

section Boot6

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

/-- `‖ψ(X_i)‖ ‖(S_z+µ)^{-1}ϕ(Z_i)‖`. -/
noncomputable def fPR (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) (i : Fin n) : ℝ :=
  ‖M.ψ (D i).2.1‖ * ‖Rz M μ (M.ϕ (D i).1)‖

/-- `‖ψ(X_i)‖ ‖(Ŝ_z+µ)^{-1}ϕ(Z_i)‖`. -/
noncomputable def fPRh (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) (i : Fin n) : ℝ :=
  ‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖

/-- `‖ϕ(Z_i)‖ ⟪ϕ(Z_i),(S_z+µ)^{-1}ϕ(Z_i)⟫^{1/2}`. -/
noncomputable def fZR (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) (i : Fin n) : ℝ :=
  ‖M.ϕ (D i).1‖ * Real.sqrt ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ

/-- `‖ϕ(Z_i)‖ ‖(Ŝ_z+µ)^{-1}ϕ(Z_i)‖`. -/
noncomputable def fZRh (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) (i : Fin n) : ℝ :=
  ‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖

/-- `‖ε_i ϕ(Z_i)‖`. -/
noncomputable def fEP (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (i : Fin n) : ℝ :=
  ‖resid M (D i) • M.ϕ (D i).1‖

/-- `‖(S_z+µ)^{-1} ε_i ϕ(Z_i)‖`. -/
noncomputable def fREP (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) (i : Fin n) : ℝ :=
  ‖Rz M μ (resid M (D i) • M.ϕ (D i).1)‖

lemma fam_pR (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ : ℝ) {G : ℝ}
    (h : (n : ℝ)⁻¹ * ∑ i, ‖M.ψ (D i).2.1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤ G) :
    rms (fPR M n D μ) ≤ Real.sqrt G := by
  apply rms_le_of
  simpa only [fPR, mul_pow] using h

lemma fam_zR (hM : Standing M κx κz σbar) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) {μ : ℝ}
    (hμ : 0 < μ) {G : ℝ}
    (h : (n : ℝ)⁻¹ * ∑ i, ‖M.ϕ (D i).1‖ ^ 2 * ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ ≤ G) :
    rms (fZR M n D μ) ≤ Real.sqrt G := by
  have e : ∀ i, fZR M n D μ i ^ 2 =
      ‖M.ϕ (D i).1‖ ^ 2 * ⟪M.ϕ (D i).1, Rz M μ (M.ϕ (D i).1)⟫_ℝ := fun i => by
    unfold fZR
    rw [mul_pow, Real.sq_sqrt]
    rw [real_inner_comm]; exact Rg_pos (Sz_posSym M hM) hμ _
  apply rms_le_of
  simp only [e]; exact h

/-- Pointwise Lemma E.8 transfer: `‖(Ŝ_z+µ)^{-1}u‖ ≤ ‖(S_z+µ)^{-1}u‖ + δz(1+2δz)/µ ‖u‖`. -/
lemma RzHat_le (hM : Standing M κx κz σbar) (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) {μ dz : ℝ}
    (hμ : 0 < μ) (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ dz) (hdz2 : dz ≤ 1 / 2) (u : Hz) :
    ‖RzHat M n D μ u‖ ≤ ‖Rz M μ u‖ + dz * (1 + 2 * dz) / μ * ‖u‖ := by
  have h := E8 (Sz_posSym M hM) (SzHat_posSym M n D) hμ hdz hdz2 u
  have h2 := norm_sub_norm_le (Rg (SzHat M n D) μ u) (Rg (Sz M) μ u)
  have e1 : RzHat M n D μ u = Rg (SzHat M n D) μ u := rfl
  have e2 : Rz M μ u = Rg (Sz M) μ u := rfl
  rw [e1, e2]; linarith

lemma fam_pRh (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ η : ℝ} (hμ : 0 < μ)
    (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ deltaZ M κz n μ η)
    (hdz2 : deltaZ M κz n μ η ≤ 1 / 2)
    (h9 : (n : ℝ)⁻¹ * ∑ i, ‖M.ψ (D i).2.1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤
      deltaPPPmu M κx κz n μ η) :
    rms (fPRh M n D μ) ≤ Real.sqrt (deltaPPmu M κx κz n μ η) := by
  set dz := deltaZ M κz n μ η
  have hdz0 : 0 ≤ dz := (norm_nonneg _).trans hdz
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  set c := dz * (1 + 2 * dz) / μ
  have hc : 0 ≤ c := by positivity
  have hK : 0 ≤ kap κx κz * c := mul_nonneg (mul_nonneg hκx hκz) hc
  have hpt : ∀ i, fPRh M n D μ i ≤ fPR M n D μ i + kap κx κz * c := fun i => by
    unfold fPRh fPR kap
    have h1 := RzHat_le M hM n D hμ hdz hdz2 (M.ϕ (D i).1)
    have hψ := hM.2.2.2.2.2.2.1 (D i).2.1
    have hϕ := hM.2.2.2.2.2.2.2.1 (D i).1
    have hψ0 := norm_nonneg (M.ψ (D i).2.1)
    have h2 : ‖M.ψ (D i).2.1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖ ≤
        ‖M.ψ (D i).2.1‖ * (‖Rz M μ (M.ϕ (D i).1)‖ + c * ‖M.ϕ (D i).1‖) :=
      mul_le_mul_of_nonneg_left h1 hψ0
    have h3 : ‖M.ψ (D i).2.1‖ * ‖M.ϕ (D i).1‖ ≤ κx * κz :=
      mul_le_mul hψ hϕ (norm_nonneg _) hκx
    have h4 : c * (‖M.ψ (D i).2.1‖ * ‖M.ϕ (D i).1‖) ≤ c * (κx * κz) :=
      mul_le_mul_of_nonneg_left h3 hc
    calc _ ≤ _ := h2
      _ = ‖M.ψ (D i).2.1‖ * ‖Rz M μ (M.ϕ (D i).1)‖ +
          c * (‖M.ψ (D i).2.1‖ * ‖M.ϕ (D i).1‖) := by ring
      _ ≤ _ := by linarith
  have hr := rms_shift hn hK (fun i => by unfold fPRh; positivity) hpt
  have h3 := fam_pR M n D μ h9
  have hd0 : 0 ≤ deltaPPPmu M κx κz n μ η :=
    le_trans (by positivity) h9
  have e : deltaPPmu M κx κz n μ η =
      2 * deltaPPPmu M κx κz n μ η + 2 * (kap κx κz * c) ^ 2 := by
    simp only [deltaPPmu, deltaPPPmu, c, dz]; ring
  rw [e]
  have := sqrt_add_le_sqrt hd0 hK
  linarith

lemma fam_zRh (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ η : ℝ} (hμ : 0 < μ)
    (hdz : ‖Rz M μ ∘L (SzHat M n D - Sz M)‖ ≤ deltaZ M κz n μ η)
    (hdz2 : deltaZ M κz n μ η ≤ 1 / 2)
    (h8 : (n : ℝ)⁻¹ * ∑ i, ‖M.ϕ (D i).1‖ ^ 2 * ‖Rz M μ (M.ϕ (D i).1)‖ ^ 2 ≤
      κz ^ 2 * nz M μ + 2 * lfun η * (2 * κz ^ 4 / (μ ^ 2 * n) +
        Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n)))) :
    rms (fZRh M n D μ) ≤ Real.sqrt (deltaPmu M κz n μ η) := by
  set dz := deltaZ M κz n μ η
  have hdz0 : 0 ≤ dz := (norm_nonneg _).trans hdz
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  set c := dz * (1 + 2 * dz) / μ
  have hc : 0 ≤ c := by positivity
  have hK : 0 ≤ κz ^ 2 * c := by positivity
  set g : Fin n → ℝ := fun i => ‖M.ϕ (D i).1‖ * ‖Rz M μ (M.ϕ (D i).1)‖
  have hpt : ∀ i, fZRh M n D μ i ≤ g i + κz ^ 2 * c := fun i => by
    unfold fZRh
    have h1 := RzHat_le M hM n D hμ hdz hdz2 (M.ϕ (D i).1)
    have hϕ := hM.2.2.2.2.2.2.2.1 (D i).1
    have hϕ0 := norm_nonneg (M.ϕ (D i).1)
    have h2 : ‖M.ϕ (D i).1‖ * ‖RzHat M n D μ (M.ϕ (D i).1)‖ ≤
        ‖M.ϕ (D i).1‖ * (‖Rz M μ (M.ϕ (D i).1)‖ + c * ‖M.ϕ (D i).1‖) :=
      mul_le_mul_of_nonneg_left h1 hϕ0
    have h3 : ‖M.ϕ (D i).1‖ * ‖M.ϕ (D i).1‖ ≤ κz * κz := mul_le_mul hϕ hϕ hϕ0 hκz
    have h4 : c * (‖M.ϕ (D i).1‖ * ‖M.ϕ (D i).1‖) ≤ c * (κz * κz) :=
      mul_le_mul_of_nonneg_left h3 hc
    calc _ ≤ _ := h2
      _ = g i + c * (‖M.ϕ (D i).1‖ * ‖M.ϕ (D i).1‖) := by simp only [g]; ring
      _ ≤ g i + κz ^ 2 * c := by nlinarith
  have hr := rms_shift hn hK (fun i => by unfold fZRh; positivity) hpt
  have h3 : rms g ≤ Real.sqrt (κz ^ 2 * nz M μ + 2 * lfun η * (2 * κz ^ 4 / (μ ^ 2 * n) +
        Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n)))) := by
    apply rms_le_of; simpa only [g, mul_pow] using h8
  have hd0 : 0 ≤ κz ^ 2 * nz M μ + 2 * lfun η * (2 * κz ^ 4 / (μ ^ 2 * n) +
        Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n))) :=
    le_trans (by positivity) h8
  have e : deltaPmu M κz n μ η =
      2 * (κz ^ 2 * nz M μ + 2 * lfun η * (2 * κz ^ 4 / (μ ^ 2 * n) +
        Real.sqrt (κz ^ 6 * nz M μ / (μ ^ 2 * n)))) + 2 * (κz ^ 2 * c) ^ 2 := by
    simp only [deltaPmu, c, dz]; ring
  rw [e]
  have := sqrt_add_le_sqrt hd0 hK
  linarith

end Boot6

end UniformKIV.F1L

namespace UniformKIV.F1L

section GbSub

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Gb_sub' (c d : Fin n → E) (hm : Fin n → Fin n → ℝ) :
    Gb c hm - Gb d hm = Gb (fun i => c i - d i) hm := by
  unfold Gb
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, sub_sub_sub_comm]

end GbSub

section Boot7

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {κx κz σbar : ℝ}

/-- Lemma F.10 aggregated: `E_n‖V̂_i‖² ≤ S1F²`. -/
lemma rmsV (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ lam η : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (hδz : deltaZ M κz n μ η ≤ 1 / 2) (hD : F1Good M κx κz σbar n D μ η) :
    rms (fun i => ‖Vhat M n D μ lam i‖) ≤ S1F M κx κz σbar n D μ lam η := by
  obtain ⟨_, hg2, -, hdz, -, h6, -, h8, h9, -⟩ := hD
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  have hg20 : 0 ≤ gt2 κz σbar n η := (norm_nonneg _).trans hg2
  have hsl : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (mul_pos hlam hμ)
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl2 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hDh : 0 ≤ DeltaH M n D μ lam := norm_nonneg _
  have hkap : 0 ≤ kap κx κz := mul_nonneg hκx hκz
  have h := rms_lin3 hn (F := fun i => ‖Vhat M n D μ lam i‖) (f1 := fPRh M n D μ)
    (f2 := fZRh M n D μ) (f3 := fEP M n D)
    (K := kap κx κz * DeltaH M n D μ lam / Real.sqrt (lam * μ) +
      2 * kap κx κz * κx * DeltaH M n D μ lam / (lam * Real.sqrt μ) +
      κz ^ 2 * κx * DeltaH M n D μ lam / (2 * Real.sqrt lam * μ) +
      2 * DeltaH M n D μ lam)
    (c1 := gt2 κz σbar n η / lam) (c2 := gt2 κz σbar n η / (2 * Real.sqrt (lam * μ)))
    (c3 := 1 / (2 * Real.sqrt (lam * μ))) (by positivity) (by positivity) (by positivity)
    (by positivity)
    (fun i => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact F10_pt M hM n hn D hμ hlam hg2 i)
  have e1 := fam_pRh M hM n hn D hμ hdz hδz h9
  have e2 := fam_zRh M hM n hn D hμ hdz hδz h8
  have e3 : rms (fEP M n D) ≤ Real.sqrt (gammaP κz σbar n η) := rms_le_of h6
  have m1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ gt2 κz σbar n η / lam by positivity)
  have m2 := mul_le_mul_of_nonneg_left e2
    (show 0 ≤ gt2 κz σbar n η / (2 * Real.sqrt (lam * μ)) by positivity)
  have m3 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 1 / (2 * Real.sqrt (lam * μ)) by positivity)
  unfold S1F
  linarith

/-- Lemma F.12 aggregated: `E_n‖T̂^{-1}(w_i - ŵ_i)‖² ≤ S2F²`. -/
lemma rmsW (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    {μ lam η : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) (hη0 : 0 < η) (hη1 : η < 1)
    (hδz : deltaZ M κz n μ η ≤ 1 / 2) (hD : F1Good M κx κz σbar n D μ η) :
    rms (fun i => ‖Tig (SzHat M n D) (SHat M n D) μ lam
      (wPop M n D μ lam i - wHat M n D μ lam i)‖) ≤ S2F M κx κz σbar n D μ lam η := by
  obtain ⟨hg1, hg2, -, hdz, hdPz, h6, h7, h8, h9, h10⟩ := hD
  have hκx : 0 ≤ κx := hM.2.2.2.1.le
  have hκz : 0 ≤ κz := hM.2.2.2.2.1.le
  have hg10 : 0 ≤ gt1 κx κz n η := (norm_nonneg _).trans hg1
  have hg20 : 0 ≤ gt2 κz σbar n η := (norm_nonneg _).trans hg2
  have hdz0 : 0 ≤ deltaZ M κz n μ η := (norm_nonneg _).trans hdz
  have hl := lfun_pos hη0 hη1
  have hdPz0 : 0 ≤ deltaPz M κz n μ η := by unfold deltaPz; positivity
  have hsl : 0 < Real.sqrt (lam * μ) := Real.sqrt_pos.2 (mul_pos hlam hμ)
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hsl2 : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  have hDh : 0 ≤ DeltaHml M n D μ lam := norm_nonneg _
  have hb : 0 ≤ biasNorm M μ lam := norm_nonneg _
  have hv : 0 ≤ projBias M μ lam := Real.sqrt_nonneg _
  have hkap : 0 ≤ kap κx κz := mul_nonneg hκx hκz
  have h := rms_lin6 hn
    (F := fun i => ‖Tig (SzHat M n D) (SHat M n D) μ lam
      (wPop M n D μ lam i - wHat M n D μ lam i)‖)
    (f1 := fPR M n D μ) (f2 := fREP M n D μ) (f3 := fEP M n D) (f4 := fPRh M n D μ)
    (f5 := fZR M n D μ) (f6 := fZRh M n D μ)
    (K := deltaZ M κz n μ η * kap κx κz * biasNorm M μ lam / Real.sqrt (lam * μ) +
      kap κx κz * DeltaHml M n D μ lam / (2 * Real.sqrt (lam * μ)) +
      kap κx κz * κx * DeltaHml M n D μ lam / (lam * Real.sqrt μ) +
      κz ^ 2 * κx * DeltaHml M n D μ lam / (2 * Real.sqrt lam * μ))
    (c1 := gt1 κx κz n η * biasNorm M μ lam / lam) (c2 := gt1 κx κz n η / lam)
    (c3 := deltaZ M κz n μ η / Real.sqrt (lam * μ))
    (c4 := deltaPz M κz n μ η * projBias M μ lam / lam + gt1 κx κz n η * biasNorm M μ lam / lam +
        gt2 κz σbar n η / lam)
    (c5 := gt1 κx κz n η * projBias M μ lam / (lam * μ) +
        deltaZ M κz n μ η * projBias M μ lam / Real.sqrt (lam * μ))
    (c6 := deltaPz M κz n μ η * projBias M μ lam / (2 * Real.sqrt (lam * μ)) +
        gt1 κx κz n η * biasNorm M μ lam / (2 * Real.sqrt (lam * μ)) +
        gt2 κz σbar n η / (2 * Real.sqrt (lam * μ)))
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity)
    (fun i => by
      rw [abs_of_nonneg (norm_nonneg _)]
      exact F12_pt M hM n hn D hμ hlam hg1 hg2 hdz hdPz i)
  have e1 := fam_pR M n D μ h9
  have e2 : rms (fREP M n D μ) ≤ Real.sqrt (gammaPP M κz σbar n μ η) := rms_le_of h7
  have e3 : rms (fEP M n D) ≤ Real.sqrt (gammaP κz σbar n η) := rms_le_of h6
  have e4 := fam_pRh M hM n hn D hμ hdz hδz h9
  have e5 := fam_zR M hM n D hμ h10
  have e6 := fam_zRh M hM n hn D hμ hdz hδz h8
  have m1 := mul_le_mul_of_nonneg_left e1
    (show 0 ≤ gt1 κx κz n η * biasNorm M μ lam / lam by positivity)
  have m2 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ gt1 κx κz n η / lam by positivity)
  have m3 := mul_le_mul_of_nonneg_left e3
    (show 0 ≤ deltaZ M κz n μ η / Real.sqrt (lam * μ) by positivity)
  have m4 := mul_le_mul_of_nonneg_left e4
    (show 0 ≤ deltaPz M κz n μ η * projBias M μ lam / lam +
      gt1 κx κz n η * biasNorm M μ lam / lam + gt2 κz σbar n η / lam by positivity)
  have m5 := mul_le_mul_of_nonneg_left e5
    (show 0 ≤ gt1 κx κz n η * projBias M μ lam / (lam * μ) +
        deltaZ M κz n μ η * projBias M μ lam / Real.sqrt (lam * μ) by positivity)
  have m6 := mul_le_mul_of_nonneg_left e6
    (show 0 ≤ deltaPz M κz n μ η * projBias M μ lam / (2 * Real.sqrt (lam * μ)) +
        gt1 κx κz n η * biasNorm M μ lam / (2 * Real.sqrt (lam * μ)) +
        gt2 κz σbar n η / (2 * Real.sqrt (lam * μ)) by positivity)
  unfold S2F
  linarith

/-- The second bootstrap coefficient `T^{-1}(ŵ_i - w_i)`. -/
noncomputable def c2F (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (i : Fin n) : Hx :=
  Tig (Sz M) (S M) μ lam (wHat M n D μ lam i - wPop M n D μ lam i)

omit [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
  [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz] in
/-- `B - Z_B = (T̂^{-1} - T^{-1}) G(ŵ) + G(T^{-1}(ŵ - w))` (proof of Theorem F.1, p. 87). -/
lemma boot_dec (n : ℕ) (D : Fin n → 𝒵 × 𝒳 × ℝ) (μ lam : ℝ) (hm : Fin n → Fin n → ℝ) :
    bootB M n D μ lam hm - ZB M n D μ lam hm =
      (Tig (SzHat M n D) (SHat M n D) μ lam - Tig (Sz M) (S M) μ lam)
          (Gb (wHat M n D μ lam) hm) + Gb (c2F M n D μ lam) hm := by
  have e1 : bootB M n D μ lam hm = Gb (Vhat M n D μ lam) hm := rfl
  have e2 : ZB M n D μ lam hm = Gb (Vpop M n D μ lam) hm := rfl
  rw [e1, e2, Gb_sub', ← Gb_map, ← Gb_add]
  congr 1
  funext i
  simp only [Pi.add_apply, c2F, ContinuousLinearMap.sub_apply, map_sub]
  abel

/-- The deterministic part of Theorem F.1 on the two good Gaussian events. -/
lemma det_bound (hM : Standing M κx κz σbar) (n : ℕ) (hn : 1 ≤ n) (μ lam η : ℝ) (hμ : 0 < μ)
    (hlam : 0 < lam) (hη0 : 0 < η) (hη1 : η < 1)
    (hδB : 3 * deltaOp M κx κz n μ lam η ≤ 1 / 2) (hδz : deltaZ M κz n μ η ≤ 1 / 2)
    (D : Fin n → 𝒵 × 𝒳 × ℝ) (hD : F1Good M κx κz σbar n D μ η)
    (hop : ‖TmlInv M μ lam ∘L (TmuHat M n D μ - Tmu M μ)‖ ≤ deltaOp M κx κz n μ lam η)
    (hm : Fin n → Fin n → ℝ)
    (g1 : ¬ (Ceta η * Real.sqrt (∑ i, ∑ j, ‖wG (Vhat M n D μ lam) i j‖ ^ 2) <
      ‖∑ i, ∑ j, hm i j • wG (Vhat M n D μ lam) i j‖))
    (g2 : ¬ (Ceta η * Real.sqrt (∑ i, ∑ j, ‖wG (c2F M n D μ lam) i j‖ ^ 2) <
      ‖∑ i, ∑ j, hm i j • wG (c2F M n D μ lam) i j‖)) :
    ‖bootB M n D μ lam hm - ZB M n D μ lam hm‖ ≤ boundF1 M κx κz σbar n D μ lam η := by
  set δ := deltaOp M κx κz n μ lam η
  set T := Tg (Sz M) (S M) μ
  set T' := Tg (SzHat M n D) (SHat M n D) μ
  have hT : PosSym T := Tg_posSym (Sz_posSym M hM) hμ (S M)
  have hT' : PosSym T' := Tg_posSym (SzHat_posSym M n D) hμ (SHat M n D)
  have hop' : ‖Rg T lam ∘L (T' - T)‖ ≤ δ := hop
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hop'
  have h3 := F3 hT hT' hlam hop' (by linarith)
  have hF4 := F4 hT hT' hlam h3 hδB
  set δB := 3 * δ
  have hδB0 : 0 ≤ δB := by positivity
  have hC : 0 ≤ Ceta η := by unfold Ceta; positivity
  -- the two Gaussian bounds
  have b1 := Gb_bound hn (Vhat M n D μ lam) hη0 hm g1
  have b2 := Gb_bound hn (c2F M n D μ lam) hη0 hm g2
  have r1 := rmsV M hM n hn D hμ hlam hδz hD
  have r2 := rmsW M hM n hn D hμ hlam hη0 hη1 hδz hD
  -- first term
  have eV : Rg T' lam (Gb (wHat M n D μ lam) hm) = Gb (Vhat M n D μ lam) hm := by
    rw [← Gb_map]; rfl
  have t1 : ‖(Tig (SzHat M n D) (SHat M n D) μ lam - Tig (Sz M) (S M) μ lam)
      (Gb (wHat M n D μ lam) hm)‖ ≤ 2 * δB * ‖Gb (Vhat M n D μ lam) hm‖ := by
    have h := hF4 (Gb (wHat M n D μ lam) hm)
    have e : (Tig (SzHat M n D) (SHat M n D) μ lam - Tig (Sz M) (S M) μ lam)
        (Gb (wHat M n D μ lam) hm) =
        Rg T' lam (Gb (wHat M n D μ lam) hm) - Rg T lam (Gb (wHat M n D μ lam) hm) := rfl
    rw [e]
    calc _ ≤ _ := h
      _ = _ := by rw [eV]
  -- second term: pointwise comparison
  have hc2 : ∀ i, |‖c2F M n D μ lam i‖| ≤ (1 + 2 * δB) *
      ‖Tig (SzHat M n D) (SHat M n D) μ lam (wPop M n D μ lam i - wHat M n D μ lam i)‖ := by
    intro i
    rw [abs_of_nonneg (norm_nonneg _)]
    set y := wHat M n D μ lam i - wPop M n D μ lam i
    have hy : wPop M n D μ lam i - wHat M n D μ lam i = -y := by simp [y]
    have e : ‖Tig (SzHat M n D) (SHat M n D) μ lam (wPop M n D μ lam i - wHat M n D μ lam i)‖
        = ‖Rg T' lam y‖ := by rw [hy, map_neg, norm_neg]; rfl
    rw [e]
    have h4 := hF4 y
    have h5 := norm_sub_norm_le (Rg T lam y) (Rg T' lam y)
    have h6 : ‖Rg T lam y - Rg T' lam y‖ = ‖Rg T' lam y - Rg T lam y‖ := norm_sub_rev _ _
    have e2 : c2F M n D μ lam i = Rg T lam y := rfl
    rw [e2]
    linarith
  have r2' : rms (fun i => ‖c2F M n D μ lam i‖) ≤ (1 + 2 * δB) * S2F M κx κz σbar n D μ lam η := by
    refine (rms_mono hc2).trans ?_
    rw [rms_cmul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left r2 (by positivity)
  -- assemble
  have hR1 := rms_nonneg (fun i => ‖Vhat M n D μ lam i‖)
  have hR2 := rms_nonneg (fun i => ‖c2F M n D μ lam i‖)
  have hS1 : 0 ≤ S1F M κx κz σbar n D μ lam η := hR1.trans r1
  have hS2 : 0 ≤ S2F M κx κz σbar n D μ lam η :=
    (rms_nonneg _).trans r2
  have s214 : Real.sqrt 2 ≤ Real.sqrt 14 := Real.sqrt_le_sqrt (by norm_num)
  have s2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have c60 : Real.sqrt 2 * (1 + 2 * δB) ≤ Real.sqrt (60 * (1 + 4 * δB ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have a1 : Real.sqrt 2 * rms (fun i => ‖Vhat M n D μ lam i‖) ≤
      Real.sqrt 14 * S1F M κx κz σbar n D μ lam η := mul_le_mul s214 r1 hR1 (Real.sqrt_nonneg _)
  have a2 : Real.sqrt 2 * rms (fun i => ‖c2F M n D μ lam i‖) ≤
      Real.sqrt (60 * (1 + 4 * δB ^ 2)) * S2F M κx κz σbar n D μ lam η := by
    calc _ ≤ Real.sqrt 2 * ((1 + 2 * δB) * S2F M κx κz σbar n D μ lam η) :=
          mul_le_mul_of_nonneg_left r2' s2
      _ = (Real.sqrt 2 * (1 + 2 * δB)) * S2F M κx κz σbar n D μ lam η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right c60 hS2
  rw [boundF1_eq M κx κz σbar n D hμ hlam η, boot_dec]
  calc _ ≤ ‖(Tig (SzHat M n D) (SHat M n D) μ lam - Tig (Sz M) (S M) μ lam)
          (Gb (wHat M n D μ lam) hm)‖ + ‖Gb (c2F M n D μ lam) hm‖ := norm_add_le _ _
    _ ≤ 2 * δB * (Ceta η * (Real.sqrt 2 * rms (fun i => ‖Vhat M n D μ lam i‖))) +
        Ceta η * (Real.sqrt 2 * rms (fun i => ‖c2F M n D μ lam i‖)) := by
          refine add_le_add (t1.trans ?_) b2
          exact mul_le_mul_of_nonneg_left b1 (by positivity)
    _ ≤ 2 * δB * (Ceta η * (Real.sqrt 14 * S1F M κx κz σbar n D μ lam η)) +
        Ceta η * (Real.sqrt (60 * (1 + 4 * δB ^ 2)) * S2F M κx κz σbar n D μ lam η) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left a2 hC)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a1 hC) (by positivity)
    _ = _ := by ring

end Boot7

end UniformKIV.F1L

open UniformKIV UniformKIV.F1L in
theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (κx κz σbar : ℝ) (hM : Standing M κx κz σbar)
    (n : ℕ) (hn : 1 ≤ n) (μ lam η : ℝ) (hμ : 0 < μ) (hlam : 0 < lam)
    (hη0 : 0 < η) (hη1 : η < 1)
    (hδB : 3 * deltaOp M κx κz n μ lam η ≤ 1 / 2) (hδz : deltaZ M κz n μ η ≤ 1 / 2)
    (D : Fin n → 𝒵 × 𝒳 × ℝ) (hD : F1Good M κx κz σbar n D μ η)
    (hop : ‖TmlInv M μ lam ∘L (TmuHat M n D μ - Tmu M μ)‖ ≤ deltaOp M κx κz n μ lam η) :
    (multLaw n {hm | boundF1 M κx κz σbar n D μ lam η <
      ‖bootB M n D μ lam hm - ZB M n D μ lam hm‖}).toReal ≤ 2 * η := by
  set bad1 := {h : Fin n → Fin n → ℝ | Ceta η *
    Real.sqrt (∑ i, ∑ j, ‖wG (Vhat M n D μ lam) i j‖ ^ 2) <
      ‖∑ i, ∑ j, h i j • wG (Vhat M n D μ lam) i j‖}
  set bad2 := {h : Fin n → Fin n → ℝ | Ceta η *
    Real.sqrt (∑ i, ∑ j, ‖wG (c2F M n D μ lam) i j‖ ^ 2) <
      ‖∑ i, ∑ j, h i j • wG (c2F M n D μ lam) i j‖}
  have hsub : {hm : Fin n → Fin n → ℝ | boundF1 M κx κz σbar n D μ lam η <
      ‖bootB M n D μ lam hm - ZB M n D μ lam hm‖} ⊆ bad1 ∪ bad2 := by
    intro hm hb
    by_contra hc
    simp only [Set.mem_union, not_or] at hc
    exact absurd hb (not_lt.2 (det_bound M hM n hn μ lam η hμ hlam hη0 hη1 hδB hδz D hD hop hm
      hc.1 hc.2))
  have t1 := gauss_tail (wG (Vhat M n D μ lam)) hη0 hη1
  have t2 := gauss_tail (wG (c2F M n D μ lam)) hη0 hη1
  calc _ ≤ (multLaw n (bad1 ∪ bad2)).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ ≤ (multLaw n bad1 + multLaw n bad2).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le _ _)
    _ = (multLaw n bad1).toReal + (multLaw n bad2).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ η + η := add_le_add t1 t2
    _ = 2 * η := by ring
