-- Prove2me | Definitions.hex_ca.hex_be.Def_Chemotaxis_PDE_Interval_IntervalChemFluxLipschitz
-- name    : Chemotaxis_PDE_Interval_IntervalChemFluxLipschitz
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:47:24.113185+00:00
-- url     : https://prove2.me/theorems/cabef9d5-18da-584a-8a04-c5173dc3aeac
-- title:
--   Lipschitz bounds for the chemotactic flux and the small-time contraction criterion
-- statement:
--   For $\beta\ge0$ and $r_1,r_2\ge0$, the sensitivity satisfies
--   $$
--   |(1+r_1)^{-\beta}-(1+r_2)^{-\beta}|\le\beta|r_1-r_2|.
--   $$
--   An auxiliary product bound is $|pqr|\le PQR$ whenever $|p|\le P$, $|q|\le Q$, $|r|\le R$, and $Q,R\ge0$. For two triples $(a_i,g_i,v_i)$ with $v_i\ge0$, take the bounds $|a_i|\le M$ and $|g_i|\le B_G$ and suppose the differences in $a$, $g$, and $v$ are bounded by $d$, $L_Gd$, and $L_Rd$, respectively. The difference in the flux values $a_i g_i(1+v_i)^{-\beta}$ is bounded by the same expression as in the quotient form
--   $$
--   \left|\frac{a_1g_1}{(1+v_1)^\beta}-\frac{a_2g_2}{(1+v_2)^\beta}\right|\le (B_G+ML_G+MB_G\beta L_R)d.
--   $$
--   For every $A,B\ge0$ and every $\delta>0$, there exists $T>0$ such that
--   $$
--   A\sqrt T+BT<\delta.
--   $$
--   In particular, the threshold $1$ is attained strictly by taking $T=(A+B+1)^{-2}$.
--
--   The flux estimates turn simultaneous pointwise bounds for density, signal gradient, and nonnegative signal into a bound for flux differences. The scalar time estimate makes a mild-map Lipschitz factor of the form $A\sqrt T+BT$ strictly smaller than one.
-- source:
--   Chemotaxis/PDE/Interval/IntervalChemFluxLipschitz.lean, lines 24-160, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

section
open Set Real
noncomputable section
namespace Chemotaxis.IntervalChemFluxLipschitz
/-- **`(1+r)^{−β}` is `β`-Lipschitz on `[0,∞)`** (`β ≥ 0`).  The base `1+r ≥ 1` is
nonzero, so `f(r)=(1+r)^{−β}` is differentiable with `f'(r)=−β(1+r)^{−β−1}`, and
`|f'(r)| = β(1+r)^{−β−1} ≤ β` since `(1+r)^{−β−1} ≤ 1` (base `≥ 1`, exponent
`≤ 0`).  Hence the mean-value Lipschitz bound. -/
theorem oneAddRpow_neg_lipschitz {β : ℝ} (hβ : 0 ≤ β) {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    |(1 + r₁) ^ (-β) - (1 + r₂) ^ (-β)| ≤ β * |r₁ - r₂| := by
  set f : ℝ → ℝ := fun r => (1 + r) ^ (-β) with hf
  set fp : ℝ → ℝ := fun r => -β * (1 + r) ^ (-β - 1) with hfp
  have hder : ∀ r ∈ Set.Ici (0:ℝ), HasDerivWithinAt f (fp r) (Set.Ici 0) r := by
    intro r hr
    have hbase : (0:ℝ) < 1 + r := by have := (Set.mem_Ici.mp hr); linarith
    have hpow : HasDerivAt (fun b : ℝ => b ^ (-β)) (-β * (1 + r) ^ (-β - 1)) (1 + r) :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hbase))
    have hinner : HasDerivAt (fun r : ℝ => 1 + r) 1 r := by
      have hsimpa := (hasDerivAt_const r (1:ℝ)).add (hasDerivAt_id r)
      simp only [zero_add] at hsimpa
      exact hsimpa
    have hcomp : HasDerivAt f (-β * (1 + r) ^ (-β - 1) * 1) r := by
      have hsimpa := hpow.comp r hinner
      exact hsimpa
    rw [mul_one] at hcomp
    exact hcomp.hasDerivWithinAt
  have hbound : ∀ r ∈ Set.Ici (0:ℝ), ‖fp r‖ ≤ β := by
    intro r hr
    have hbase : (1:ℝ) ≤ 1 + r := by have := (Set.mem_Ici.mp hr); linarith
    have hle1 : (1 + r) ^ (-β - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hbase (by linarith)
    have hpos : 0 ≤ (1 + r) ^ (-β - 1) := Real.rpow_nonneg (by linarith) _
    rw [hfp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hpos]
    calc β * (1 + r) ^ (-β - 1) ≤ β * 1 := by gcongr
      _ = β := mul_one β
  have hconv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (convex_Ici 0) (Set.mem_Ici.mpr hr₂) (Set.mem_Ici.mpr hr₁)
  simpa [hf, Real.norm_eq_abs] using hconv
/-- Helper: `|p·q·r| ≤ pb·qb·rb` from `|p|≤pb, |q|≤qb, |r|≤rb` (`qb,rb ≥ 0`). -/
 theorem abs_mulThree_le {p q r pb qb rb : ℝ}
    (hp : |p| ≤ pb) (hq : |q| ≤ qb) (hr : |r| ≤ rb) (hqb : 0 ≤ qb) :
    |p * q * r| ≤ pb * qb * rb := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hp hq (abs_nonneg _) (le_trans (abs_nonneg _) hp))
    hr (abs_nonneg _) (mul_nonneg (le_trans (abs_nonneg _) hp) hqb)
/-- **glue1 (value core) — flux-value Lipschitz.**  The chemotaxis flux value
`a·g·(1+v)^{−β}` (mass `a = u`, gradient `g = ∂ₓR`, signal `v = R ≥ 0`) is
Lipschitz in `(a,g,v)` on the bounded ball, with constant
`L_Q = B_G + M·L_G + M·B_G·β·L_R`.  Telescoping
`a₁g₁w₁−a₂g₂w₂ = (a₁−a₂)g₁w₁ + a₂(g₁−g₂)w₁ + a₂g₂(w₁−w₂)`, with `0 ≤ wᵢ ≤ 1`
(`vᵢ ≥ 0`) and `|w₁−w₂| ≤ β·L_R·d` (`oneAddRpow_neg_lipschitz`). -/
theorem chemFluxValue_lipschitz {β M B_G d L_G L_R : ℝ} (hβ : 0 ≤ β)
    {a₁ a₂ g₁ g₂ v₁ v₂ : ℝ}
    (ha₂ : |a₂| ≤ M) (hg₁ : |g₁| ≤ B_G) (hg₂ : |g₂| ≤ B_G)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (had : |a₁ - a₂| ≤ d) (hgd : |g₁ - g₂| ≤ L_G * d) (hvd : |v₁ - v₂| ≤ L_R * d)
    (hBnn : 0 ≤ B_G) :
    |a₁ * g₁ * (1 + v₁) ^ (-β) - a₂ * g₂ * (1 + v₂) ^ (-β)|
      ≤ (B_G + M * L_G + M * B_G * β * L_R) * d := by
  set w₁ : ℝ := (1 + v₁) ^ (-β) with hw₁
  set w₂ : ℝ := (1 + v₂) ^ (-β) with hw₂
  have hw₁_nn : 0 ≤ w₁ := Real.rpow_nonneg (by linarith) _
  have hw₂_nn : 0 ≤ w₂ := Real.rpow_nonneg (by linarith) _
  have hw₁_le : w₁ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hwabs : |w₁| ≤ 1 := by rw [abs_of_nonneg hw₁_nn]; exact hw₁_le
  have hwd : |w₁ - w₂| ≤ β * (L_R * d) := by
    calc |w₁ - w₂| ≤ β * |v₁ - v₂| := oneAddRpow_neg_lipschitz hβ hv₁ hv₂
      _ ≤ β * (L_R * d) := mul_le_mul_of_nonneg_left hvd hβ
  have htel : a₁ * g₁ * w₁ - a₂ * g₂ * w₂
      = (a₁ - a₂) * g₁ * w₁ + a₂ * (g₁ - g₂) * w₁ + a₂ * g₂ * (w₁ - w₂) := by ring
  rw [htel]
  have hb1 : |(a₁ - a₂) * g₁ * w₁| ≤ d * B_G * 1 :=
    abs_mulThree_le had hg₁ hwabs hBnn
  have hb2 : |a₂ * (g₁ - g₂) * w₁| ≤ M * (L_G * d) * 1 :=
    abs_mulThree_le ha₂ hgd hwabs (le_trans (abs_nonneg _) hgd)
  have hb3 : |a₂ * g₂ * (w₁ - w₂)| ≤ M * B_G * (β * (L_R * d)) :=
    abs_mulThree_le ha₂ hg₂ hwd hBnn
  calc |(a₁ - a₂) * g₁ * w₁ + a₂ * (g₁ - g₂) * w₁ + a₂ * g₂ * (w₁ - w₂)|
      ≤ |(a₁ - a₂) * g₁ * w₁ + a₂ * (g₁ - g₂) * w₁| + |a₂ * g₂ * (w₁ - w₂)| :=
        abs_add_le _ _
    _ ≤ (|(a₁ - a₂) * g₁ * w₁| + |a₂ * (g₁ - g₂) * w₁|) + |a₂ * g₂ * (w₁ - w₂)| := by
        gcongr; exact abs_add_le _ _
    _ ≤ (d * B_G * 1 + M * (L_G * d) * 1) + M * B_G * (β * (L_R * d)) := by gcongr
    _ = (B_G + M * L_G + M * B_G * β * L_R) * d := by ring
/-- **glue1 — chemotaxis flux sup-Lipschitz (`/(1+v)^β` form).**  The actual flux
quotient `a·g/(1+v)^β` (`= a·g·(1+v)^{−β}` since `v ≥ 0`) is Lipschitz at every
point, directly from the value core.  This is the interface consumed by the
contraction (glue2 / Atom E): the caller supplies the pointwise resolver bounds
(`a = u` bounded, `g = ∂ₓR` bounded+Lipschitz via Atom B, `v = R ≥ 0` bounded+
Lipschitz via Atom B + O1). -/
theorem chemFlux_div_lipschitz {β M B_G d L_G L_R : ℝ} (hβ : 0 ≤ β)
    {a₁ a₂ g₁ g₂ v₁ v₂ : ℝ}
    (ha₂ : |a₂| ≤ M) (hg₁ : |g₁| ≤ B_G) (hg₂ : |g₂| ≤ B_G)
    (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (had : |a₁ - a₂| ≤ d) (hgd : |g₁ - g₂| ≤ L_G * d) (hvd : |v₁ - v₂| ≤ L_R * d)
    (hBnn : 0 ≤ B_G) :
    |a₁ * g₁ / (1 + v₁) ^ β - a₂ * g₂ / (1 + v₂) ^ β|
      ≤ (B_G + M * L_G + M * B_G * β * L_R) * d := by
  have hcv : ∀ {v : ℝ}, 0 ≤ v → (1 + v) ^ (-β) = ((1 + v) ^ β)⁻¹ := by
    intro v hv; rw [Real.rpow_neg (by linarith)]
  have heq : ∀ {a g v : ℝ}, 0 ≤ v → a * g / (1 + v) ^ β = a * g * (1 + v) ^ (-β) := by
    intro a g v hv; rw [hcv hv, div_eq_mul_inv]
  rw [heq hv₁, heq hv₂]
  exact chemFluxValue_lipschitz hβ ha₂ hg₁ hg₂ hv₁ hv₂ had hgd hvd hBnn
/-- **Small-time contraction.**  For `A, B ≥ 0` there is a `T > 0` with
`A·√T + B·T < 1` (explicitly `T = 1/(A+B+1)²`).  Applied with
`A = 2|χ₀|·C·C_Q`, `B = C_L` this is the "取 T 小" step that makes the weak mild
map `Φ` a contraction: `‖Φu−Φw‖ ≤ (A·√T + B·T)·‖u−w‖`. -/
theorem exists_small_contraction_time {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ T : ℝ, 0 < T ∧ A * Real.sqrt T + B * T < 1 := by
  set c : ℝ := A + B + 1 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨1 / c ^ 2, by positivity, ?_⟩
  have hsqrt : Real.sqrt (1 / c ^ 2) = 1 / c := by
    rw [show (1:ℝ) / c ^ 2 = (1 / c) ^ 2 from by rw [div_pow, one_pow],
      Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hkey : A * c + B < c ^ 2 := by rw [hc]; nlinarith [hA, hB, sq_nonneg (A + B)]
  have hform : A * (1 / c) + B * (1 / c ^ 2) = (A * c + B) / c ^ 2 := by
    field_simp
  rw [hform, div_lt_one (by positivity)]
  exact hkey
end Chemotaxis.IntervalChemFluxLipschitz
end
end

section
open Set Real
noncomputable section
/-- Parameterized version: `A * √T + B * T < δ` for any `δ > 0`. -/
theorem Chemotaxis.PDE.exists_small_contraction_time_target
    {A B δ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 < T ∧ A * Real.sqrt T + B * T < δ := by
  obtain ⟨T, hT, hlt⟩ := Chemotaxis.IntervalChemFluxLipschitz.exists_small_contraction_time
    (div_nonneg hA hδ.le) (div_nonneg hB hδ.le)
  refine ⟨T, hT, ?_⟩
  rw [show A / δ * Real.sqrt T + B / δ * T = (A * Real.sqrt T + B * T) / δ from by ring] at hlt
  exact (div_lt_one hδ).mp hlt
end
end


