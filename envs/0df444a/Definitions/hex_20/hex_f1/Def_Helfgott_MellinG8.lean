-- Prove2me | Definitions.hex_20.hex_f1.Def_Helfgott_MellinG8
-- name    : Helfgott_MellinG8
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:48:28.866833+00:00
-- url     : https://prove2.me/theorems/20f15c71-56a7-5610-be85-f1334525ba37
-- title:
--   Mellin core MellinG8
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
import Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
import Definitions.hex_a7.hex_ed.Def_Helfgott_MellinG1
import Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
import Definitions.hex_cd.hex_06.Def_Helfgott_MellinG3
import Definitions.hex_73.hex_e0.Def_Helfgott_MellinG4
import Definitions.hex_66.hex_aa.Def_Helfgott_MellinG5
import Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6
import Definitions.hex_e1.hex_a7.Def_Helfgott_MellinG7

set_option maxHeartbeats 0

/- ===== TernaryGoldbach/Explicit/ExplicitBoundGen.lean ===== -/

/-!
# Explicit-formula bounds for a general admissible smoothing

For `χ` primitive `≠ 1` (`LDatum` `ldatum_L`, `PolyDatum` `polyDatum_L`) and for `ζ`, with the
smoothing-specific inputs as hypotheses: `|M(0)| ≤ G₀`, Plancherel bounds `Q₁, Q₂` on `ℜs = 1/2`, a
geometric tail above `T₀`, and `|M(−1/2 + iy)| ≤ K_v e^{−θ_v|y|}`.
-/

open Complex MeasureTheory Set Filter Metric
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

theorem polyDatum_L {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) : PolyDatum χ.LFunction (BP N) 11 where
  diff := DirichletCharacter.differentiable_LFunction hχ1
  center_ge := norm_L_center_ge χ
  bound := fun T w hw => norm_L_le_BP hχ hχ1 hw
  B_ge := fun T => le_trans (by norm_num) (one_le_BP (N := N) T)
  B_mono := fun T T' h => BP_mono N h
  growth := fun T0 m hT0 hm => log_BP_growth N hT0 hm
  κ_nonneg := by norm_num

/-- The vertical-line constant for a smoothing with `|M(−1/2 + iy)| ≤ K_v e^{−θ_v|y|}`. -/
noncomputable def VgL (D Kv θv : ℝ) : ℝ :=
  Kv * (2 / Real.log 2 + 4.8) * ((D + 37) * (2 / θv) + 2.6 * (2 / θv ^ 2))

/-- **The line `ℜs = −1/2`**, general smoothing, `χ`. -/
theorem norm_integral_hIntG_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {φ : ℝ → ℂ} {Kv θv : ℝ} (hθv : 0 < θv) (_hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|)))
    {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hIntG χ φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL (DN N) Kv θv := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hc₁0 : 0 ≤ c₁ := by have := Real.log_pos (by norm_num : (1:ℝ) < 2); positivity
  have hD : 0 ≤ DN N + 37 := by linarith [DN_nonneg N]
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * Kv * c₁ *
    ((DN N + 37) * Real.exp (-(θv * |y|)) + 2.6 * (|y| * Real.exp (-(θv * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθv).const_mul (DN N + 37)).add
      ((integrable_abs_mul_exp hθv).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hIntG χ φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    rw [hIntG, norm_mul, norm_mul, norm_cpow_x hx, hsre]
    have hL := norm_logDeriv_L_left hχ hχ1 y
    have hLB := LB_le_linear (N := N) y
    have hL' : ‖logDeriv χ.LFunction s‖ ≤ c₁ * (DN N + 37 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (BT N y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (BT N y / 0.355) =
          c₁ * Real.log (BT N y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left hLB hc₁0
    have hGs := hv y
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv χ.LFunction s‖ * (‖mellin φ s‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (DN N + 37 + 2.6 * |y|)) * (Kv * Real.exp (-(θv * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hL' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθv).const_mul _)
    ((integrable_abs_mul_exp hθv).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθv, integral_abs_mul_exp_neg_mul_abs hθv]
  unfold VgL; rw [← hc₁]; ring

/-- **The line `ℜs = −1/2`**, general smoothing, `ζ`. -/
theorem norm_integral_hZeta_le_gen {φ : ℝ → ℂ} {Kv θv : ℝ} (hθv : 0 < θv) (_hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|)))
    {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL 3 Kv θv := by
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * Kv * c₁ *
    ((3 + 37) * Real.exp (-(θv * |y|)) + 2.6 * (|y| * Real.exp (-(θv * |y|)))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθv).const_mul (3 + 37)).add
      ((integrable_abs_mul_exp hθv).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
    have hz : riemannZeta s ≠ 0 :=
      zeta_ne_zero_of_zetaF hs1 (zetaF_ne_zero_strip (by rw [hsre]; norm_num) (by rw [hsre]; norm_num))
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x hx, hsre]
    have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
      rw [logDeriv_zetaF_eq hs1 hz]; ring
    have hL := norm_logDeriv_leftD ldatum_zeta y
    have hLB := log_Bz_le y
    have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * |y|) := by
      refine hL.trans ?_
      have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
          c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
    have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre] at this
      norm_num at this ⊢; linarith
    have hc₁1 : 2 / 3 ≤ c₁ := by
      have : 0 ≤ 2 / Real.log 2 := by positivity
      rw [hc₁]; linarith
    have hld' : ‖logDeriv riemannZeta s‖ ≤ c₁ * (3 + 37 + 2.6 * |y|) := by
      rw [hld]; refine (norm_sub_le _ _).trans ?_; nlinarith
    have hGs := hv y
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (‖mellin φ s‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (3 + 37 + 2.6 * |y|)) * (Kv * Real.exp (-(θv * |y|)) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hld' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθv).const_mul _)
    ((integrable_abs_mul_exp hθv).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθv, integral_abs_mul_exp_neg_mul_abs hθv]
  unfold VgL; rw [← hc₁]; ring

theorem final_combine {x E0 E1 E2 V A : ℝ} (_hx : 0 < x) (hA : A ≤ x ^ (-(1 / 2) : ℝ) * V / (2 * π)) :
    E0 + √x * E1 + x * E2 + A ≤ E0 + √x * E1 + x * E2 + x ^ (-(1 / 2) : ℝ) * V / (2 * π) := by
  linarith

/-- **Explicit-formula bound, general smoothing, `χ` primitive `≠ 1`.** -/
theorem norm_SsumG_le_gen {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 1 ≤ x)
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hG : ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    {G0 : ℝ} (hM0 : ‖mellin φ 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, mellin φ (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖mellin φ s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {Kv θv : ℝ} (hθv : 0 < θv) (hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|))) :
    ‖SsumG χ φ x‖ ≤ G0 * Z3g (BP N) 0 + √x * E1g (BP N) T0 Q1 Q2 +
      x * E2g (BP N) 11 T0 EB' EA' ρB ρA + x ^ (-(1 / 2) : ℝ) * VgL (DN N) Kv θv / (2 * π) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_gen hχ hχ1 hφ hx0
  set I0 := ∫ y : ℝ, hIntG χ φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hcls : ∀ T : ℝ, ∀ u ∈ zerosRectD χ.LFunction T,
      χ.LFunction u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)) := by
    intro T u hu
    obtain ⟨h1, -, h3⟩ := zerosRect_cases hχ hχ1 (T := T) hu
    exact ⟨h1, h3⟩
  have hb : ∀ T : ℝ, ‖∑ u ∈ zerosRect χ T, (multRect χ T u : ℂ) * (mellin φ u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g (BP N) 0 + √x * E1g (BP N) T0 Q1 Q2 + x * E2g (BP N) 11 T0 EB' EA' ρB ρA := fun T =>
    zero_sum_boundG (polyDatum_L hχ hχ1) hcls hT0 hG (mellin φ) hM0 hMF hF hF' hQ1 hQ2 hF2 hF2' hFQ
      hFQ' hEB hEA hρB0 hρB1 hρA0 hρA1 htail hx T
  have h1 : ‖-SsumG χ φ x - (1 / (2 * π) : ℂ) * I0‖ ≤
      G0 * Z3g (BP N) 0 + √x * E1g (BP N) T0 Q1 Q2 + x * E2g (BP N) 11 T0 EB' EA' ρB ρA :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hb (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL (DN N) Kv θv / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hIntG_le hχ hχ1 hθv hKv hv hx0) (by positivity)
  have e : SsumG χ φ x = -((-SsumG χ φ x - (1 / (2 * π) : ℂ) * I0) + (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Explicit-formula bound, general smoothing, `ζ`.** -/
theorem norm_SsumG_zeta_le_gen {φ : ℝ → ℂ} {K c : ℝ} (hφ : GoodSmoothing φ K c) {x : ℝ} (hx : 1 ≤ x)
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    {G0 : ℝ} (hM0 : ‖mellin φ 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, mellin φ (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖mellin φ s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {Kv θv : ℝ} (hθv : 0 < θv) (hKv : 0 ≤ Kv)
    (hv : ∀ y : ℝ, ‖mellin φ (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ Kv * Real.exp (-(θv * |y|))) :
    ‖SsumG (1 : DirichletCharacter ℂ 1) φ x - mellin φ 1 * x‖ ≤ G0 * Z3g BPz2 0 +
      √x * E1g BPz2 T0 Q1 Q2 + x * E2g BPz2 10 T0 EB' EA' ρB ρA +
        x ^ (-(1 / 2) : ℝ) * VgL 3 Kv θv / (2 * π) := by
  have hx0 : 0 < x := by linarith
  obtain ⟨Tk, -, hlim⟩ := explicit_formula_zeta hφ hx0
  set I0 := ∫ y : ℝ, hZeta φ x (((-1 / 2 : ℝ) : ℂ) + y * I) with hI0
  have hG : ∀ ρ : ℂ, zetaF ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h2 h3
    have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h2; simp at h2
    have : riemannZeta ρ = 0 := by
      rw [zetaF_of_ne hρ1] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd (sub_eq_zero.1 h) hρ1
      · exact h
    exact hRH ρ this h1 h2 h3
  have hb : ∀ T : ℝ, ‖∑ u ∈ zerosRectD zetaF T, (multRectD zetaF T u : ℂ) * (mellin φ u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g BPz2 0 + √x * E1g BPz2 T0 Q1 Q2 + x * E2g BPz2 10 T0 EB' EA' ρB ρA := fun T =>
    zero_sum_boundG polyDatum_zeta2 (fun T u hu => zerosRectD_zetaF_cases hu) hT0 hG (mellin φ) hM0
      hMF hF hF' hQ1 hQ2 hF2 hF2' hFQ hFQ' hEB hEA hρB0 hρB1 hρA0 hρA1 htail hx T
  have h1 : ‖mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0‖ ≤
      G0 * Z3g BPz2 0 + √x * E1g BPz2 T0 Q1 Q2 + x * E2g BPz2 10 T0 EB' EA' ρB ρA :=
    le_of_tendsto' ((continuous_norm.tendsto _).comp hlim) fun k => hb (Tk k)
  have h2 : ‖(1 / (2 * π) : ℂ) * I0‖ ≤ x ^ (-(1 / 2) : ℝ) * VgL 3 Kv θv / (2 * π) := by
    rw [norm_mul]
    have : ‖(1 / (2 * π) : ℂ)‖ = 1 / (2 * π) := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [this, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (norm_integral_hZeta_le_gen hθv hKv hv hx0) (by positivity)
  have e : SsumG (1 : DirichletCharacter ℂ 1) φ x - mellin φ 1 * x =
      -((mellin φ 1 * x - SsumG (1 : DirichletCharacter ℂ 1) φ x - (1 / (2 * π) : ℂ) * I0) +
        (1 / (2 * π) : ℂ) * I0) := by ring
  rw [e, norm_neg]
  exact (norm_add_le _ _).trans (by linarith)

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/MellinPlancherelGen.lean ===== -/

/-!
# Mellin–Plancherel on `ℜs = 1/2`, for a general smoothing

If `Φ(u) = e^{−u/2} φ(e^{−u})` is continuous with `|Φ(u)| ≤ C e^{−c|u|}`, then `F(t) = M φ(1/2 + it)`
is `C¹` with `∫|F|² = 2π ∫₀^∞ |φ|²` and `∫|F'|² = 2π ∫₀^∞ (log v)² |φ(v)|² dv` (as `MellinPlancherel` for
`η(t) e(δt)`).
-/

open Complex MeasureTheory Set Filter FourierTransform
open scoped Real

namespace TernaryGoldbach.Explicit

/-- `Φ(u) = e^{−u/2} φ(e^{−u})`. -/
noncomputable def PhiG (φ : ℝ → ℂ) (u : ℝ) : ℂ := Real.exp (-(1 / 2) * u) • φ (Real.exp (-u))

/-- The hypotheses of Mellin–Plancherel. -/
structure PlancherelData (φ : ℝ → ℂ) (C c : ℝ) : Prop where
  cont : Continuous (PhiG φ)
  c_pos : 0 < c
  bound : ∀ u : ℝ, ‖PhiG φ u‖ ≤ C * Real.exp (-(c * |u|))

variable {φ : ℝ → ℂ} {C c : ℝ}

theorem norm_smul_PhiG_le (hp : PlancherelData φ C c) (x : ℝ) :
    ‖x • PhiG φ x‖ ≤ (2 * C / c) * Real.exp (-((c / 2) * |x|)) := by
  have hc := hp.c_pos
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := hp.bound x
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hp.bound 0); simp at this; exact this
  have h2 : |x| ≤ 2 / c * Real.exp ((c / 2) * |x|) := by
    have := Real.add_one_le_exp ((c / 2) * |x|)
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]; nlinarith [abs_nonneg x]
  have h3 : Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|)) = Real.exp (-((c / 2) * |x|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * ‖PhiG φ x‖ ≤ (2 / c * Real.exp ((c / 2) * |x|)) * (C * Real.exp (-(c * |x|))) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = (2 * C / c) * (Real.exp ((c / 2) * |x|) * Real.exp (-(c * |x|))) := by ring
    _ = _ := by rw [h3]

theorem integrable_PhiG (hp : PlancherelData φ C c) : Integrable (PhiG φ) :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).1

theorem memLp_PhiG (hp : PlancherelData φ C c) : MemLp (PhiG φ) 2 :=
  (integrable_memLp_of_exp hp.cont hp.c_pos hp.bound).2

theorem integrable_smul_PhiG (hp : PlancherelData φ C c) : Integrable fun x : ℝ => x • PhiG φ x :=
  (integrable_memLp_of_exp (continuous_id.smul hp.cont) (half_pos hp.c_pos) (norm_smul_PhiG_le hp)).1

/-- `F(t) = M φ(1/2 + it)`. -/
noncomputable def flineG (φ : ℝ → ℂ) (t : ℝ) : ℂ := 𝓕 (PhiG φ) (t / (2 * π))

/-- The integrand of `F'`. -/
noncomputable def PhiDG (φ : ℝ → ℂ) (x : ℝ) : ℂ := (-2 * π * I * x) • PhiG φ x

/-- `F'(t)`. -/
noncomputable def flineDG (φ : ℝ → ℂ) (t : ℝ) : ℂ := (1 / (2 * π) : ℝ) • 𝓕 (PhiDG φ) (t / (2 * π))

theorem mellin_half_eq (φ : ℝ → ℂ) (t : ℝ) :
    mellin φ (((1 / 2 : ℝ) : ℂ) + t * I) = flineG φ t := by
  rw [mellin_eq_fourier, flineG]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add]
  rfl

theorem norm_PhiDG_le (hp : PlancherelData φ C c) (x : ℝ) :
    ‖PhiDG φ x‖ ≤ 2 * π * (2 * C / c) * Real.exp (-((c / 2) * |x|)) := by
  have e : PhiDG φ x = (-2 * π * I) * (x • PhiG φ x) := by
    rw [PhiDG, smul_eq_mul, Complex.real_smul]; ring
  rw [e, norm_mul]
  have : ‖-2 * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [this, mul_assoc (2 * π)]
  exact mul_le_mul_of_nonneg_left (norm_smul_PhiG_le hp x) (by positivity)

theorem integrable_memLp_PhiDG (hp : PlancherelData φ C c) :
    Integrable (PhiDG φ) ∧ MemLp (PhiDG φ) 2 := by
  have hc : Continuous (PhiDG φ) := by
    have := hp.cont
    unfold PhiDG
    exact (by fun_prop : Continuous fun x : ℝ => (-2 * π * I * x)).smul this
  exact integrable_memLp_of_exp hc (half_pos hp.c_pos) (norm_PhiDG_le hp)

theorem hasDerivAt_flineG (hp : PlancherelData φ C c) (t : ℝ) :
    HasDerivAt (flineG φ) (flineDG φ t) t := by
  have h := Real.hasDerivAt_fourier (integrable_PhiG hp) (integrable_smul_PhiG hp) (t / (2 * π))
  have h2 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * π)
  exact h.scomp t h2

theorem continuous_flineG (hp : PlancherelData φ C c) : Continuous (flineG φ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_flineG hp t).continuousAt

theorem continuous_flineDG (hp : PlancherelData φ C c) : Continuous (flineDG φ) := by
  have hc : Continuous (𝓕 (PhiDG φ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (integrable_memLp_PhiDG hp).1
  have h2 : Continuous fun t : ℝ => t / (2 * π) := by fun_prop
  unfold flineDG
  exact (hc.comp h2).const_smul (1 / (2 * π) : ℝ)

theorem norm_PhiG_sq (φ : ℝ → ℂ) (u : ℝ) :
    ‖PhiG φ u‖ ^ 2 = Real.exp (-u) * ‖φ (Real.exp (-u))‖ ^ 2 := by
  rw [PhiG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

theorem integral_norm_sq_PhiG (φ : ℝ → ℂ) :
    ∫ u, ‖PhiG φ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), ‖φ v‖ ^ 2 := by
  simp_rw [norm_PhiG_sq]; exact integral_exp_neg_comp (fun v => ‖φ v‖ ^ 2)

theorem integral_sq_mul_norm_sq_PhiG (φ : ℝ → ℂ) :
    ∫ u, u ^ 2 * ‖PhiG φ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * ‖φ v‖ ^ 2 := by
  rw [← integral_exp_neg_comp (fun v => Real.log v ^ 2 * ‖φ v‖ ^ 2)]
  congr 1; ext u
  rw [norm_PhiG_sq, Real.log_exp]; ring

theorem integrable_norm_sq_flineG (hp : PlancherelData φ C c) :
    Integrable fun t => ‖flineG φ t‖ ^ 2 := by
  have hM := TernaryGoldbach.memLp_fourier (integrable_PhiG hp) (memLp_PhiG hp)
  have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  exact h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)

theorem integrable_norm_sq_flineDG (hp : PlancherelData φ C c) :
    Integrable fun t => ‖flineDG φ t‖ ^ 2 := by
  have hM := TernaryGoldbach.memLp_fourier (integrable_memLp_PhiDG hp).1 (integrable_memLp_PhiDG hp).2
  have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have h2 := (h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)).const_mul ((1 / (2 * π)) ^ 2)
  refine h2.congr (Eventually.of_forall fun t => ?_)
  simp only [flineDG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]

theorem integral_norm_sq_flineG (hp : PlancherelData φ C c) :
    ∫ t, ‖flineG φ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), ‖φ v‖ ^ 2 := by
  simp only [flineG]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (PhiG φ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos (by positivity), smul_eq_mul,
    TernaryGoldbach.integral_norm_sq_fourier (integrable_PhiG hp) (memLp_PhiG hp),
    integral_norm_sq_PhiG]

theorem integral_norm_sq_flineDG (hp : PlancherelData φ C c) :
    ∫ t, ‖flineDG φ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * ‖φ v‖ ^ 2 := by
  have hpi : 0 < 2 * π := by positivity
  have e1 : ∀ t, ‖flineDG φ t‖ ^ 2 = (1 / (2 * π)) ^ 2 * ‖𝓕 (PhiDG φ) (t / (2 * π))‖ ^ 2 := by
    intro t
    rw [flineDG, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [e1]
  rw [integral_const_mul]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (PhiDG φ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos hpi, smul_eq_mul, TernaryGoldbach.integral_norm_sq_fourier
    (integrable_memLp_PhiDG hp).1 (integrable_memLp_PhiDG hp).2]
  have e2 : ∀ x, ‖PhiDG φ x‖ ^ 2 = (2 * π) ^ 2 * (x ^ 2 * ‖PhiG φ x‖ ^ 2) := by
    intro x
    have e : PhiDG φ x = (-2 * π * I) * (x • PhiG φ x) := by
      rw [PhiDG, smul_eq_mul, Complex.real_smul]; ring
    rw [e, norm_mul, norm_smul, Real.norm_eq_abs]
    have : ‖-2 * π * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this, mul_pow, mul_pow (|x|), sq_abs]
  simp_rw [e2]
  rw [integral_const_mul, integral_sq_mul_norm_sq_PhiG]
  field_simp

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/EtaPlusBound.lean ===== -/

/-!
# The explicit-formula bounds for `η₊(t) e(δt)`

`PlancherelData (fP δ) 3.4 1`, `∫₀^∞ (log v)² η₊(v)² dv ≤ 3.15² (1 − √π/2) ≤ 1.129`, and the bounds of
`EtaPlusMellin` in `norm_SsumG_le_gen` (`χ` primitive `≠ 1`) and `norm_SsumG_zeta_le_gen` (`ζ`), under GRH
up to `T₀ ≥ 200 + max(10π|δ|, 50)`. `A ≥ ∫₀^∞ η₊²` is a parameter.
-/

open Complex MeasureTheory Set Filter Metric FourierTransform
open scoped Real Topology ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Explicit

open TernaryGoldbach.Helfgott (etaPlus)

theorem norm_PhiG_fP_le (δ u : ℝ) : ‖PhiG (fP δ) u‖ ≤ 3.4 * Real.exp (-(1 * |u|)) := by
  rw [PhiG, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h := norm_fP_le (δ := δ) (Real.exp_pos (-u)).le
  have e1 : Real.exp (-(1 / 2) * u) * (Real.exp (-u) * Real.exp (-Real.exp (-u) ^ 2 / 2)) =
      Real.exp (-(3 / 2) * u + -Real.exp (-u) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-(1 / 2) * u) * ‖fP δ (Real.exp (-u))‖
      ≤ Real.exp (-(1 / 2) * u) * (3.15 * (Real.exp (-u) * Real.exp (-Real.exp (-u) ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 3.15 * Real.exp (-(3 / 2) * u + -Real.exp (-u) ^ 2 / 2) := by rw [← e1]; ring
    _ ≤ 3.4 * Real.exp (-(1 * |u|)) := by
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu]
          have h0 : Real.exp (-(3 / 2) * u + -Real.exp (-u) ^ 2 / 2) ≤ Real.exp (-(1 * u)) := by
            apply Real.exp_le_exp.2
            have := sq_nonneg (Real.exp (-u))
            nlinarith
          have hp := Real.exp_pos (-(1 * u))
          linarith
        · rw [abs_of_nonpos hu]
          set a := -u with ha
          have ha0 : 0 ≤ a := by linarith
          have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * a by linarith)
          have hsq : Real.exp (-u) ^ 2 = Real.exp (2 * a) := by
            rw [← Real.exp_nat_mul]; congr 1
          rw [hsq]
          have hle : -(3 / 2) * u + -Real.exp (2 * a) / 2 ≤ 1 / 16 + -(1 * -u) := by
            have hu' : u = -a := by rw [ha]; ring
            rw [hu']; nlinarith [sq_nonneg (a - 3 / 4)]
          have h16 : Real.exp (1 / 16) ≤ 1.07 := by
            have := Real.exp_bound' (x := 1 / 16) (by norm_num) (by norm_num) (n := 3) (by norm_num)
            norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
          calc 3.15 * Real.exp (-(3 / 2) * u + -Real.exp (2 * a) / 2)
              ≤ 3.15 * Real.exp (1 / 16 + -(1 * -u)) := by gcongr
            _ = 3.15 * (Real.exp (1 / 16) * Real.exp (-(1 * -u))) := by rw [Real.exp_add]
            _ ≤ 3.15 * (1.07 * Real.exp (-(1 * -u))) := by gcongr
            _ ≤ 3.4 * Real.exp (-(1 * -u)) := by nlinarith [Real.exp_pos (-(1 * -u))]

theorem continuous_PhiG_fP (δ : ℝ) : Continuous (PhiG (fP δ)) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  unfold PhiG
  refine (by fun_prop : Continuous fun u : ℝ => Real.exp (-(1 / 2) * u)).continuousAt.smul ?_
  exact ContinuousAt.comp (g := fP δ) (continuousAt_fP δ (Real.exp_pos (-u)))
    (by fun_prop : ContinuousAt (fun u : ℝ => Real.exp (-u)) u)

theorem plancherelData_fP (δ : ℝ) : PlancherelData (fP δ) 3.4 1 where
  cont := continuous_PhiG_fP δ
  c_pos := one_pos
  bound := norm_PhiG_fP_le δ

theorem norm_fP_sq (δ v : ℝ) : ‖fP δ v‖ ^ 2 = etaPlus v ^ 2 := by rw [norm_fP, sq_abs]

/-- `∫₀^∞ (log v)² η₊(v)² dv ≤ 1.129`. -/
theorem integral_log_sq_etaPlus_sq_le :
    ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaPlus v ^ 2 ≤ 1.129 := by
  have i5 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 3) (by norm_num) (by norm_num)
  have i3 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 1) (by norm_num) (by norm_num)
  have i4 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 2) (by norm_num) (by norm_num)
  set R : ℝ → ℝ := fun v => 3.15 ^ 2 * (v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ)) + v ^ (1:ℝ) * Real.exp (-v ^ (2:ℝ)) -
    2 * (v ^ (2:ℝ) * Real.exp (-v ^ (2:ℝ)))) with hR
  have j1 : IntegrableOn (fun v : ℝ => v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ)) +
      v ^ (1:ℝ) * Real.exp (-v ^ (2:ℝ))) (Ioi 0) := i5.add i3
  have j2 : IntegrableOn (fun v : ℝ => 2 * (v ^ (2:ℝ) * Real.exp (-v ^ (2:ℝ)))) (Ioi 0) := i4.const_mul 2
  have iR : IntegrableOn R (Ioi 0) := (j1.sub j2).const_mul _
  have hpt : ∀ v ∈ Ioi (0:ℝ), Real.log v ^ 2 * etaPlus v ^ 2 ≤ R v := by
    intro v (hv : 0 < v)
    have h := log_sq_le v hv
    have he : etaPlus v ^ 2 ≤ 3.15 ^ 2 * (v ^ (2:ℝ) * Real.exp (-v ^ (2:ℝ))) := by
      have h1 := norm_fP_le (δ := 0) hv.le
      rw [norm_fP] at h1
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at this
      have hnp : etaPlus v ^ 2 ≤ 3.15 ^ 2 * (v ^ 2 * Real.exp (-v ^ 2)) := by
        refine this.trans (le_of_eq ?_)
        have e : Real.exp (-v ^ 2 / 2) ^ 2 = Real.exp (-v ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [mul_pow, mul_pow, e]
      simpa [Real.rpow_two] using hnp
    have e : R v = (v + v⁻¹ - 2) * (3.15 ^ 2 * (v ^ (2:ℝ) * Real.exp (-v ^ (2:ℝ)))) := by
      simp only [hR]
      have h3 : v ^ (3:ℝ) = v * v ^ (2:ℝ) := by
        rw [show (3:ℝ) = 1 + 2 by norm_num, Real.rpow_add hv, Real.rpow_one]
      have h1 : v ^ (1:ℝ) = v⁻¹ * v ^ (2:ℝ) := by
        rw [show (2:ℝ) = 1 + 1 by norm_num, Real.rpow_add hv, Real.rpow_one, ← mul_assoc,
          inv_mul_cancel₀ hv.ne', one_mul]
      rw [h3, h1]; ring
    rw [e]
    have hlog0 := sq_nonneg (Real.log v)
    calc Real.log v ^ 2 * etaPlus v ^ 2 ≤ Real.log v ^ 2 * (3.15 ^ 2 * (v ^ (2:ℝ) * Real.exp (-v ^ (2:ℝ)))) :=
          mul_le_mul_of_nonneg_left he hlog0
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  have iL : IntegrableOn (fun v => Real.log v ^ 2 * etaPlus v ^ 2) (Ioi 0) := by
    refine iR.mono' ((Real.measurable_log.pow_const 2).mul
      (TernaryGoldbach.MajorArcs.measurable_etaPlus.pow_const 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt v hv
  refine (setIntegral_mono_on iL iR measurableSet_Ioi hpt).trans ?_
  have hs : ∫ v in Ioi (0:ℝ), R v = 3.15 ^ 2 * ((∫ v in Ioi (0:ℝ), v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) +
      (∫ v in Ioi (0:ℝ), v ^ (1:ℝ) * Real.exp (-v ^ (2:ℝ))) -
        2 * ∫ v in Ioi (0:ℝ), v ^ (2:ℝ) * Real.exp (-v ^ (2:ℝ))) := by
    rw [← integral_add i5 i3, ← integral_const_mul, ← integral_sub j1 j2, ← integral_const_mul]
  rw [hs, integral_rpow_exp_sq (by norm_num), integral_rpow_exp_sq (by norm_num),
    integral_rpow_exp_sq (by norm_num)]
  rw [show ((3:ℝ) + 1) / 2 = 2 by norm_num, show ((1:ℝ) + 1) / 2 = 1 by norm_num,
    show ((2:ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_two, Real.Gamma_one,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have := sqrt_pi_bounds.1
  nlinarith

theorem integral_norm_sq_flineG_fP_le (δ : ℝ) {A : ℝ}
    (hA : ∫ v in Ioi (0:ℝ), etaPlus v ^ 2 ≤ A) :
    ∫ t, ‖flineG (fP δ) t‖ ^ 2 ≤ 2 * π * A := by
  rw [integral_norm_sq_flineG (plancherelData_fP δ)]
  simp_rw [norm_fP_sq]
  exact mul_le_mul_of_nonneg_left hA (by positivity)

theorem integral_norm_sq_flineDG_fP_le (δ : ℝ) :
    ∫ t, ‖flineDG (fP δ) t‖ ^ 2 ≤ 2 * π * 1.129 := by
  rw [integral_norm_sq_flineDG (plancherelData_fP δ)]
  simp_rw [norm_fP_sq]
  exact mul_le_mul_of_nonneg_left integral_log_sq_etaPlus_sq_le (by positivity)

theorem norm_mellin_fP_vert (δ y : ℝ) :
    ‖mellin (fP δ) (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Cg * (300 * Real.exp 1) * (2 * aH) * Real.exp (-(thP δ * |y|)) := by
  have h := norm_mellin_fP_uniform δ (s := ((-1 / 2 : ℝ) : ℂ) + y * I) (by simp) (by simp; norm_num)
  simpa using h

theorem Kv_fP_nonneg : 0 ≤ Cg * (300 * Real.exp 1) * (2 * aH) := by
  have := Cg_nonneg; have := aH_pos; positivity

/-- **The explicit-formula bound for `η₊`, `χ` primitive `≠ 1`.** -/
theorem norm_SsumG_fP_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ} (hT0 : 200 + max (10 * π * |δ|) 50 ≤ T0)
    (hG : ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    {A : ℝ} (hA0 : 0 < A) (hA : ∫ v in Ioi (0:ℝ), etaPlus v ^ 2 ≤ A) :
    ‖SsumG χ (fP δ) x‖ ≤ Cg * 300 * (2 * aH) * Z3g (BP N) 0 +
      √x * E1g (BP N) T0 (2 * π * A) (2 * π * 1.129) +
      x * E2g (BP N) 11 T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB (rhoA δ) +
      x ^ (-(1 / 2) : ℝ) * VgL (DN N) (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π) := by
  have h200 : 0 ≤ T0 - 200 := by linarith [le_max_right (10 * π * |δ|) 50]
  have hCa : 0 ≤ Cg * (2 * aH) := by have := Cg_nonneg; have := aH_pos; positivity
  exact norm_SsumG_le_gen hχ hχ1 (goodSmoothing_fP δ) hx (by linarith [le_max_right (10 * π * |δ|) 50])
    hG (norm_mellin_fP_zero δ) (mellin_half_eq (fP δ)) (hasDerivAt_flineG (plancherelData_fP δ))
    (continuous_flineDG (plancherelData_fP δ)) (by positivity) (by positivity)
    (integrable_norm_sq_flineG (plancherelData_fP δ)) (integrable_norm_sq_flineDG (plancherelData_fP δ))
    (integral_norm_sq_flineG_fP_le δ hA) (integral_norm_sq_flineDG_fP_le δ)
    (mul_nonneg hCa (EB_nonneg h200)) (mul_nonneg hCa (EA_nonneg _ δ)) (Real.exp_pos _).le rhoB_lt_one
    (Real.exp_pos _).le (rhoA_lt_one δ) (fun s h1 h2 h3 => norm_mellin_fP_tail hT0 h1 h2 h3)
    (thP_pos δ) Kv_fP_nonneg (norm_mellin_fP_vert δ)

/-- **The explicit-formula bound for `η₊`, `ζ`.** -/
theorem norm_SsumG_fP_zeta_le (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) {T0 : ℝ}
    (hT0 : 200 + max (10 * π * |δ|) 50 ≤ T0)
    (hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    {A : ℝ} (hA0 : 0 < A) (hA : ∫ v in Ioi (0:ℝ), etaPlus v ^ 2 ≤ A) :
    ‖SsumG (1 : DirichletCharacter ℂ 1) (fP δ) x - mellin (fP δ) 1 * x‖ ≤
      Cg * 300 * (2 * aH) * Z3g BPz2 0 + √x * E1g BPz2 T0 (2 * π * A) (2 * π * 1.129) +
      x * E2g BPz2 10 T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB (rhoA δ) +
      x ^ (-(1 / 2) : ℝ) * VgL 3 (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π) := by
  have h200 : 0 ≤ T0 - 200 := by linarith [le_max_right (10 * π * |δ|) 50]
  have hCa : 0 ≤ Cg * (2 * aH) := by have := Cg_nonneg; have := aH_pos; positivity
  exact norm_SsumG_zeta_le_gen (goodSmoothing_fP δ) hx (by linarith [le_max_right (10 * π * |δ|) 50])
    hRH (norm_mellin_fP_zero δ) (mellin_half_eq (fP δ)) (hasDerivAt_flineG (plancherelData_fP δ))
    (continuous_flineDG (plancherelData_fP δ)) (by positivity) (by positivity)
    (integrable_norm_sq_flineG (plancherelData_fP δ)) (integrable_norm_sq_flineDG (plancherelData_fP δ))
    (integral_norm_sq_flineG_fP_le δ hA) (integral_norm_sq_flineDG_fP_le δ)
    (mul_nonneg hCa (EB_nonneg h200)) (mul_nonneg hCa (EA_nonneg _ δ)) (Real.exp_pos _).le rhoB_lt_one
    (Real.exp_pos _).le (rhoA_lt_one δ) (fun s h1 h2 h3 => norm_mellin_fP_tail hT0 h1 h2 h3)
    (thP_pos δ) Kv_fP_nonneg (norm_mellin_fP_vert δ)

end TernaryGoldbach.Explicit


