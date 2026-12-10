-- Prove2me | Definitions.hex_27.hex_41.Def_Helfgott_Prop932C
-- name    : Helfgott_Prop932C
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T04:27:15.069712+00:00
-- url     : https://prove2.me/theorems/27413a10-05f9-5857-9c3d-1b20b03e2213
-- title:
--   [H, Prop 9.3.2] bound (v3)
-- statement:
--   [H, Prop 9.3.2]：$\eta(t)=t^2e^{-t^2/2}$，$x\ge1$，$\chi$ 模 $q$ 的原特征，假定 GRH 到高度 $T_0\ge\max(10\pi|\delta|,50)$，则 $\sum\Lambda(n)\chi(n)e(\delta n/x)\eta(n/x)=[q=1]\hat\eta(-\delta)x+O^*(\mathrm{err932N})x$；给出 $q\ge2$（`prop_9_3_2_ne`）与 $q=1$（`prop_9_3_2_one`）两个已证分支。

import Mathlib
import Definitions.hex_9c.hex_88.Def_Helfgott_GRH
import Definitions.hex_1b.hex_ce.Def_Helfgott_ExplicitBound
import Definitions.hex_76.hex_5c.Def_Helfgott_ZetaBound

open Real MeasureTheory FourierTransform Complex
open TernaryGoldbach
open scoped ArithmeticFunction.vonMangoldt BigOperators

namespace TernaryGoldbach

noncomputable def Schar {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, a n * ψ (n : ZMod q) * e (n * β)

end TernaryGoldbach

namespace TernaryGoldbach.Helfgott

noncomputable def phi (t : ℝ) : ℝ := t ^ 2 * Real.exp (-t ^ 2 / 2)

end TernaryGoldbach.Helfgott

namespace TernaryGoldbach.MajorArcs

noncomputable def phiPos (t : ℝ) : ℝ := if 0 < t then TernaryGoldbach.Helfgott.phi t else 0

open TernaryGoldbach.Helfgott (phi)
open TernaryGoldbach (Schar)
open TernaryGoldbach.Explicit (Ssum fδ E0b E1b E2b Vb errZ)

theorem Schar_eq_Ssum {q : ℕ} (χ : DirichletCharacter ℂ q) (δ x : ℝ) :
    Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x) = Ssum χ δ x := by
  unfold Schar Ssum
  congr 1; ext n
  unfold fδ TernaryGoldbach.e TernaryGoldbach.Helfgott.phi
  push_cast
  rw [show (2 * (π : ℂ) * Complex.I * ((n : ℂ) * ((δ : ℂ) / (x : ℂ)))) =
    2 * π * Complex.I * δ * ((n : ℂ) / (x : ℂ)) by ring]
  ring

/-- The error term for `q ≥ 2`: `E₂ + E₁/√x + E₀/x + V/(2π x√x)`. -/
noncomputable def errNew (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  E2b q T0 δ + E1b q T0 / √x + E0b q / x + Vb q δ / (2 * π * (x * √x))

theorem ne_one_of_primitive {q : ℕ} [NeZero q] (hq : q ≠ 1) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  apply hq
  have h1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).1 h
  rw [DirichletCharacter.IsPrimitive] at hχ
  rw [← hχ, h1]

/-- **[H, Prop 9.3.2] for `q ≥ 2`** (proved, with our constants): for `χ` primitive mod `q ≠ 1`,
`x ≥ 1`, GRH up to `T₀ ≥ max(10π|δ|, 50)`: `|Σ Λ(n) χ(n) e(δn/x) η(n/x)| ≤ err_new(q, T₀, δ, x) x`. -/
theorem prop_9_3_2_ne {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (hq : q ≠ 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x)‖ ≤ errNew q T0 δ x * x := by
  have hx0 : 0 < x := by linarith
  rw [Schar_eq_Ssum]
  refine (Explicit.norm_Ssum_le hχ (ne_one_of_primitive hq hχ) δ hx hT0
    (fun ρ h0 h1 h2 h3 => hG ρ h0 h1 h2 h3)).trans (le_of_eq ?_)
  unfold errNew
  have hs0 : 0 < √x := Real.sqrt_pos.2 hx0
  have hs : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hrp : x ^ (-(1 / 2) : ℝ) = 1 / √x := by
    rw [Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow, one_div]
  rw [hrp]
  set s := √x with hs_def
  rw [← hs]
  field_simp
  ring

/-- **[H, Prop 9.3.2] for `q = 1`** (proved, with our constants, `Explicit.norm_SsumG_zeta_le`): under RH
up to `T₀ ≥ max(10π|δ|, 50)`, `x ≥ 1`: `|Σ Λ(n) e(δn/x) η(n/x) − η̂(−δ) x| ≤ errZ(T₀, δ, x) x`. -/
theorem prop_9_3_2_one {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (hq : q = 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0)
    (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
        𝓕 (fun u => (phiPos u : ℂ)) (-δ) * x‖ ≤ errZ T0 δ x * x := by
  subst hq
  have hχ1 : χ = 1 := Subsingleton.elim _ _
  subst hχ1
  have hRH : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2 := by
    intro ρ h0 h1 h2 h3
    exact hG ρ (by rw [Explicit.LFunction_one_mod_one]; exact h0) h1 h2 h3
  have hm : mellin (fδ δ) 1 = 𝓕 (fun u => (phiPos u : ℂ)) (-δ) := by
    rw [Explicit.mellin_fδ_one]
    congr 1
  rw [Schar_eq_Ssum, Explicit.Ssum_eq_SsumG, ← hm]
  exact Explicit.norm_SsumG_zeta_le δ hx hT0 hRH

/-- The error term of `prop_9_3_2`: `errZ` for `q = 1`, `errNew` for `q ≥ 2`. -/
noncomputable def err932N (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  if q = 1 then errZ T0 δ x else errNew q T0 δ x

/-- **[H, Prop 9.3.2]** (proved, with our constants): `η(t) = t² e^{-t²/2}`, `x ≥ 1`, `χ`
primitive mod `q`, GRH up to `T₀ ≥ max(10π|δ|, 50)`:
`Σ Λ(n) χ(n) e(δn/x) η(n/x) = [q = 1] η̂(-δ) x + O*(err932N) x`. -/
theorem prop_9_3_2 {x : ℝ} (hx : 1 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((Λ n * phi (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (phiPos u : ℂ)) (-δ) * x else 0)‖ ≤ err932N q T0 δ x * x := by
  unfold err932N
  by_cases hq : q = 1
  · rw [if_pos hq, if_pos hq]
    exact prop_9_3_2_one hx δ hq χ hχ hT0 hG
  · rw [if_neg hq, if_neg hq, sub_zero]
    exact prop_9_3_2_ne hx δ hq χ hχ hT0 hG

end TernaryGoldbach.MajorArcs


