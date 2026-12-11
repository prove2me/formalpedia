-- Prove2me | Definitions.hex_5f.hex_0f.Def_Helfgott_Prop942BookV4
-- name    : Helfgott_Prop942BookV4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T07:02:44.383418+00:00
-- url     : https://prove2.me/theorems/5f0f4924-8a89-5004-a71d-ce308795614a
-- title:
--   Prop 9.4.2 from errPZ / etaPlus moments
-- statement:
--   Prop 9.4.2 from errPZ / etaPlus moments. Consolidated from calr3/ternary-goldbach major-arc chain.
-- source:
--   calr3/ternary-goldbach major arc chain

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_8d.hex_40.Def_Helfgott_EtaPlusL2_v4
import Definitions.hex_b6.hex_1b.Def_Helfgott_Cor713CharError
import Definitions.hex_04.hex_0f.Def_Helfgott_Cor713ZetaError
import Definitions.hex_9c.hex_88.Def_Helfgott_GRH
import Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6
import Definitions.hex_e1.hex_a7.Def_Helfgott_MellinG7
import Definitions.hex_20.hex_f1.Def_Helfgott_MellinG8


namespace TernaryGoldbach

-- e / LFunction_one_mod_one 已由 MellinG8 传递依赖定义，不再内联
noncomputable def Schar {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, a n * ψ (n : ZMod q) * e (n * β)

theorem ne_one_of_primitive {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  apply hq
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).1 h
  rw [DirichletCharacter.IsPrimitive] at hχ
  rw [← hχ, h1]

end TernaryGoldbach


/-!
# [H, Prop 9.4.2] (proved, with our constants)

For `η₊` (`H = 200`), `χ` primitive mod `q`, GRH up to `T₀ ≥ 200 + max(10π|δ|, 50)`, `x ≥ 1`:
`Σ Λ(n) χ(n) e(δn/x) η₊(n/x) = [q = 1] η̂₊(−δ) x + O*(err942N) x`, from `Explicit.norm_SsumG_fP_le`
(`q ≥ 2`) and `Explicit.norm_SsumG_fP_zeta_le` (`q = 1`), with `∫ η₊² ≤ 0.6403` (`EtaPlusL2`).
-/

open Real MeasureTheory FourierTransform Set
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach (Schar)
open TernaryGoldbach.Helfgott (etaPlus)
open TernaryGoldbach.Explicit (SsumG fP Cg aH Z3g E1g E2g BP BPz2 EB EA rhoB rhoA VgL DN thP)

theorem integral_etaPlus_sq_le : ∫ v in Ioi (0:ℝ), etaPlus v ^ 2 ≤ 0.6403 := by
  have h := abs_integral_sq_etaPlus_sub_le
  rw [integral_sq_etaPlus_eq_Ioi] at h
  linarith [(abs_le.1 h).2]

theorem Schar_eq_SsumG_fP {q : ℕ} (χ : DirichletCharacter ℂ q) (δ x : ℝ) :
    Schar χ (fun n => ((Λ n * etaPlus (n / x) : ℝ) : ℂ)) (δ / x) = SsumG χ (fP δ) x := by
  unfold Schar SsumG
  congr 1; ext n
  unfold fP TernaryGoldbach.e
  push_cast
  rw [show (2 * (π : ℂ) * Complex.I * ((n : ℂ) * ((δ : ℂ) / (x : ℂ)))) =
    2 * π * Complex.I * δ * ((n : ℂ) / (x : ℂ)) by ring]
  ring

theorem mellin_fP_one (δ : ℝ) : mellin (fP δ) 1 = 𝓕 (fun u => (etaPlus u : ℂ)) (-δ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * -δ) * Complex.I) • ((etaPlus v : ℝ) : ℂ) with hg
  have hR : ∫ v : ℝ, g v = ∫ v in Ioi (0:ℝ), g v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      have : u ≤ 0 := not_lt.1 hu
      simp [hg, etaPlus_of_nonpos this])).symm
  rw [hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [hg, sub_self, Complex.cpow_zero, fP, smul_eq_mul]
  push_cast; ring_nf

/-- The error term for `q ≥ 2`. -/
noncomputable def errP (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  Cg * 300 * (2 * aH) * Z3g (BP q) 0 / x + E1g (BP q) T0 (2 * π * 0.6403) (2 * π * 1.129) / √x +
    E2g (BP q) 11 T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB (rhoA δ) +
    VgL (DN q) (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π * (x * √x))

/-- The error term for `q = 1`. -/
noncomputable def errPZ (T0 δ x : ℝ) : ℝ :=
  Cg * 300 * (2 * aH) * Z3g BPz2 0 / x + E1g BPz2 T0 (2 * π * 0.6403) (2 * π * 1.129) / √x +
    E2g BPz2 10 T0 (Cg * (2 * aH) * EB (T0 - 200)) (Cg * (2 * aH) * EA (T0 - 200) δ) rhoB (rhoA δ) +
    VgL 3 (Cg * (300 * Real.exp 1) * (2 * aH)) (thP δ) / (2 * π * (x * √x))

noncomputable def err942N (q : ℕ) (T0 δ x : ℝ) : ℝ := if q = 1 then errPZ T0 δ x else errP q T0 δ x

theorem rearrange {x E0 E1 E2 V : ℝ} (hx : 0 < x) :
    E0 + √x * E1 + x * E2 + x ^ (-(1 / 2) : ℝ) * V / (2 * π) =
      (E0 / x + E1 / √x + E2 + V / (2 * π * (x * √x))) * x := by
  have hs0 : 0 < √x := Real.sqrt_pos.2 hx
  have hs : √x * √x = x := Real.mul_self_sqrt hx.le
  have hrp : x ^ (-(1 / 2) : ℝ) = 1 / √x := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  set s := √x with hs_def
  rw [← hs]
  field_simp

/-- **[H, Prop 9.4.2]** (proved, with our constants). -/
theorem prop_9_4_2 {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : 200 + max (10 * π * |δ|) 50 ≤ T0) (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((Λ n * etaPlus (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (etaPlus u : ℂ)) (-δ) * x else 0)‖ ≤ err942N q T0 δ x * x := by
  have hx0 : 0 < x := by linarith
  unfold err942N
  rw [Schar_eq_SsumG_fP]
  by_cases hq : q = 1
  · subst hq
    have hχ1 : χ = 1 := Subsingleton.elim _ _
    subst hχ1
    simp only [ite_true]; rw [← mellin_fP_one]
    have hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
      intro ρ h0 h1 h2 h3
      exact hG ρ (by rw [Explicit.LFunction_one_mod_one]; exact h0) h1 h2 h3
    refine (Explicit.norm_SsumG_fP_zeta_le δ hx hT0 hRH (by norm_num) integral_etaPlus_sq_le).trans
      (le_of_eq ?_)
    unfold errPZ
    exact rearrange hx0
  · simp only [hq, ite_false, sub_zero]
    refine (Explicit.norm_SsumG_fP_le hχ (ne_one_of_primitive hq hχ) δ hx hT0
      (fun ρ h0 h1 h2 h3 => hG ρ h0 h1 h2 h3) (by norm_num) integral_etaPlus_sq_le).trans (le_of_eq ?_)
    unfold errP
    exact rearrange hx0

end TernaryGoldbach.MajorArcs


