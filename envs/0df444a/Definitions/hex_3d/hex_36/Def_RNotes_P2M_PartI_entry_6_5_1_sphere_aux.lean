-- Prove2me | Definitions.hex_3d.hex_36.Def_RNotes_P2M_PartI_entry_6_5_1_sphere_aux
-- name    : RNotes_P2M_PartI_entry_6_5_1_sphere_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:49:34.704497+00:00
-- url     : https://prove2.me/theorems/3d36a755-6854-5baa-97e6-715713e3716f
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_5_1_sphere_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_5_1_sphere_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 28 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_5_1_sphere_aux of the rnote repository at 10b23165.

import Definitions.hex_f0.hex_bb.Def_RNotes_P2M_PartI_entry_6_3_1_ii_d2
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_40.hex_54.Def_RamanujanLostNotebook_PartI_ch06_ch6SphereConvergent
import Definitions.hex_c4.hex_c5.Def_RNotes_P2M_PartI_entry_6_3_1_iv
import Definitions.hex_31.hex_30.Def_RNotes_P2M_PartI_entry_6_3_1_ii
import Definitions.hex_bc.hex_9b.Def_RNotes_P2M_PartI_entry_6_5_2_aux
import Definitions.hex_7c.hex_7d.Def_RNotes_P2M_PartI_entry_6_5_1_sphere_limit
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Both continued fractions of Entry 6.5.1 converge on the Riemann sphere

Andrews–Berndt, Ramanujan's Lost Notebook, Part I, Entry 6.5.1 (p. 162). Fix a real `α ≥ 1` and
put `k = α² - α`, `ρ = 1 - 1/α`, `l = 1/α²`, `G(x) = ch6G 0 ρ x q`. The left fraction has partial
numerators `k + qⁿ` and denominators `1`; the right one has partial numerators `qⁿ`, `d₀ = α` and
`dₙ = α + (α - 1) qⁿ`.

* Right side: its continuants are `αⁿ⁺¹ A'ₙ`, `αⁿ B'ₙ`, where `A'ₙ, B'ₙ` are the continuants of
  `l qⁿ / (1 + ρ qⁿ)`, which converge to `W G(l)`, `W G(lq)` with `W ≠ 0` (`ch6_continuants_tendsto`).
* Left side: `Tₘ = α⁻ᵐ G(l qᵐ)` satisfies `Tₘ = Tₘ₊₁ + (k + qᵐ⁺¹) Tₘ₊₂` (from `entry_6_3_1_iv`); the
  continuants `Xₙ` satisfy the invariant `Xₙ Tₙ₊₁ + (k + qⁿ⁺¹) Xₙ₋₁ Tₙ₊₂ = T₀` or `T₁`; with the growth
  bound `|Xₙ| ≤ C αⁿ⁺¹` this gives `Xₙ / αⁿ → α T_s / (1 + ρ)`.
* `G(l)` and `G(lq)` do not vanish together (`ch6G_adjacent_ne_zero`), so both fractions converge in
  `OnePoint ℂ` to the point `G(lq) / (α G(l))` (the point `∞` when `G(l) = 0`).
-/

namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators

/-- `G(x) = ch6G 0 ρ x q` with `ρ = 1 - 1/α`. -/
noncomputable def e651G (α : ℝ) (q x : ℂ) : ℂ := ch6G 0 (1 - (α : ℂ)⁻¹) x q
/-- `Hₘ = G(l qᵐ)` with `l = 1/α²`. -/
noncomputable def e651H (α : ℝ) (q : ℂ) (m : ℕ) : ℂ := e651G α q (((α : ℂ) ^ 2)⁻¹ * q ^ m)
/-- `Tₘ = α⁻ᵐ Hₘ`. -/
noncomputable def e651T (α : ℝ) (q : ℂ) (m : ℕ) : ℂ := ((α : ℂ) ^ m)⁻¹ * e651H α q m
/-- Continuants of the left fraction `1 + (k+q)/(1 + (k+q²)/(1 + ⋯))`, `k = α² - α`. -/
noncomputable def e651S (α : ℝ) (q : ℂ) (n : ℕ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ch6Continuants (fun n => ((α : ℂ) ^ 2 - α) + q ^ n) (fun _ => 1) n
/-- Continuants of the right fraction `α + q/(α + (α-1)q + q²/(α + (α-1)q² + ⋯))`. -/
noncomputable def e651R (α : ℝ) (q : ℂ) (n : ℕ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ch6Continuants (fun n => q ^ n) (fun n => if n = 0 then (α : ℂ) else α + (α - 1) * q ^ n) n
/-- Continuants of `1 + l q/(1 + ρ q + l q²/(1 + ρ q² + ⋯))`. -/
noncomputable def e651R' (α : ℝ) (q : ℂ) (n : ℕ) : (ℂ × ℂ) × (ℂ × ℂ) :=
  ch6Continuants (fun n => ((α : ℂ) ^ 2)⁻¹ * q ^ n)
    (fun n => if n = 0 then 1 else 1 + (1 - (α : ℂ)⁻¹) * q ^ n) n

theorem e651_alpha_ne (α : ℝ) (hα : 1 ≤ α) : (α : ℂ) ≠ 0 := by
  have h : α ≠ 0 := by intro h; rw [h] at hα; norm_num at hα
  exact_mod_cast h

theorem e651_norm_alpha_pow (α : ℝ) (hα : 1 ≤ α) (n : ℕ) : ‖(α : ℂ) ^ n‖ = α ^ n := by
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]

/-- `ρ = 1 - 1/α` is real with `0 ≤ ρ < 1`. -/
theorem e651_rho_norm (α : ℝ) (hα : 1 ≤ α) : ‖(1 - (α : ℂ)⁻¹)‖ < 1 := by
  have h0 : 0 < α⁻¹ := inv_pos.mpr (by linarith)
  have h1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have he : (1 - (α : ℂ)⁻¹) = ((1 - α⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

theorem e651_hb (b q : ℂ) (hb : ‖b‖ < 1) (hq : ‖q‖ < 1) :
    ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0 := by
  intro k h
  have hx : b * q ^ (k + 1) = -1 := by linear_combination h
  have hpow : ‖q‖ ^ (k + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hn : ‖b * q ^ (k + 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    calc ‖b‖ * ‖q‖ ^ (k + 1) ≤ 1 * ‖q‖ ^ (k + 1) :=
          mul_le_mul_of_nonneg_right hb.le (by positivity)
      _ < 1 := by rw [one_mul]; exact hpow
  rw [hx, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

/-- The functional equation `G(x) = α⁻¹ G(xq) + (ρ + xq) G(xq²)` (N7). -/
theorem e651_F3 (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (x : ℂ) :
    e651G α q x = (α : ℂ)⁻¹ * e651G α q (x * q) +
      ((1 - (α : ℂ)⁻¹) + x * q) * e651G α q (x * q ^ 2) := by
  have h := (entry_6_3_1_iv (1 - (α : ℂ)⁻¹) x q hq
    (e651_hb _ q (e651_rho_norm α hα) hq)).2
  rw [show (1 : ℂ) - (1 - (α : ℂ)⁻¹) = (α : ℂ)⁻¹ by ring] at h
  simp only [e651G]
  exact h

/-- The backward recurrence `Tₘ = Tₘ₊₁ + (k + qᵐ⁺¹) Tₘ₊₂` (N8). -/
theorem e651_F4 (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    e651T α q m = e651T α q (m + 1) + (((α : ℂ) ^ 2 - α) + q ^ (m + 1)) * e651T α q (m + 2) := by
  have ha := e651_alpha_ne α hα
  have h := e651_F3 α hα q hq (((α : ℂ) ^ 2)⁻¹ * q ^ m)
  have h1 : (((α : ℂ) ^ 2)⁻¹ * q ^ m) * q = ((α : ℂ) ^ 2)⁻¹ * q ^ (m + 1) := by
    rw [pow_succ]; ring
  have h2 : (((α : ℂ) ^ 2)⁻¹ * q ^ m) * q ^ 2 = ((α : ℂ) ^ 2)⁻¹ * q ^ (m + 2) := by
    rw [pow_add]; ring
  rw [h1, h2] at h
  simp only [e651T, e651H]
  rw [h]
  field_simp
  ring

theorem e651S_step (α : ℝ) (q : ℂ) (n : ℕ) :
    e651S α q (n + 1) =
      (((e651S α q n).1.2,
        1 * (e651S α q n).1.2 + (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * (e651S α q n).1.1),
       ((e651S α q n).2.2,
        1 * (e651S α q n).2.2 + (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * (e651S α q n).2.1)) := by
  simp only [e651S, ch6Continuants]

/-- The invariant `Xₙ Tₙ₊₁ + (k + qⁿ⁺¹) Xₙ₋₁ Tₙ₊₂ = T₀` (resp. `T₁`) of the left continuants (N9). -/
theorem e651_F5 (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((e651S α q n).1.2 * e651T α q (n + 1) +
        (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * (e651S α q n).1.1 * e651T α q (n + 2) = e651T α q 0) ∧
    ((e651S α q n).2.2 * e651T α q (n + 1) +
        (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * (e651S α q n).2.1 * e651T α q (n + 2) = e651T α q 1) := by
  induction n with
  | zero =>
    constructor
    · simp only [e651S, ch6Continuants]
      simpa using (e651_F4 α hα q hq 0).symm
    · simp [e651S, ch6Continuants]
  | succ n ih =>
    rw [e651S_step]
    simp only
    constructor
    · calc
        _ = (e651S α q n).1.2 * e651T α q (n + 1) +
              (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * (e651S α q n).1.1 * e651T α q (n + 2) := by
              rw [e651_F4 α hα q hq (n + 1)]
              ring
        _ = _ := ih.1
    · calc
        _ = (e651S α q n).2.2 * e651T α q (n + 1) +
              (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * (e651S α q n).2.1 * e651T α q (n + 2) := by
              rw [e651_F4 α hα q hq (n + 1)]
              ring
        _ = _ := ih.2

/-- The product `∏_{j<n} (1 + |q|ʲ)`. -/
noncomputable def e651M (q : ℂ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, (1 + ‖q‖ ^ j)

theorem e651M_nonneg (q : ℂ) (n : ℕ) : 0 ≤ e651M q n := by
  unfold e651M
  exact Finset.prod_nonneg fun j _ => by positivity

theorem e651_norm_k (α : ℝ) (hα : 1 ≤ α) : ‖(α : ℂ) ^ 2 - α‖ = α ^ 2 - α := by
  have he : (α : ℂ) ^ 2 - α = ((α ^ 2 - α : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]

/-- Growth of the left continuants: `|Xₙ| ≤ αⁿ⁺¹ Mₙ`, `|Xₙ₋₁| ≤ αⁿ Mₙ` (N11). -/
theorem e651S_bound (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖(e651S α q n).1.2‖ ≤ α ^ (n + 1) * e651M q n ∧
    ‖(e651S α q n).1.1‖ ≤ α ^ n * e651M q n ∧
    ‖(e651S α q n).2.2‖ ≤ α ^ (n + 1) * e651M q n ∧
    ‖(e651S α q n).2.1‖ ≤ α ^ n * e651M q n := by
  induction n with
  | zero =>
    have h0 : e651S α q 0 = ((1, 1), (0, 1)) := rfl
    have hM0 : e651M q 0 = 1 := by simp [e651M]
    rw [h0, hM0]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num <;> linarith
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hMstep : e651M q (n + 1) = e651M q n * (1 + ‖q‖ ^ n) := by
      simp [e651M, Finset.prod_range_succ]
    have hM0 : 0 ≤ e651M q n := e651M_nonneg q n
    have hMle : e651M q n ≤ e651M q (n + 1) := by
      rw [hMstep]
      have hfac : (1 : ℝ) ≤ 1 + ‖q‖ ^ n := by
        have := pow_nonneg (norm_nonneg q) n; linarith
      exact le_mul_of_one_le_right hM0 hfac
    have hqle : ‖q‖ ^ (n + 1) ≤ ‖q‖ ^ n :=
      pow_le_pow_of_le_one (norm_nonneg q) (le_of_lt hq) (Nat.le_succ n)
    have hα0 : 0 ≤ α := by linarith
    have hα2 : 1 ≤ α ^ 2 := by nlinarith
    have hk0 : 0 ≤ α ^ 2 - α := by nlinarith
    have hP : 0 ≤ α ^ n * e651M q n := mul_nonneg (pow_nonneg hα0 n) hM0
    have ht : ‖q‖ ^ (n + 1) ≤ α ^ 2 * ‖q‖ ^ n :=
      hqle.trans (le_mul_of_one_le_left (pow_nonneg (norm_nonneg q) n) hα2)
    have hstep (x y : ℂ) (hx : ‖x‖ ≤ α ^ (n + 1) * e651M q n)
        (hy : ‖y‖ ≤ α ^ n * e651M q n) :
        ‖1 * x + (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * y‖ ≤ α ^ (n + 1 + 1) * e651M q (n + 1) := by
      have hc : ‖((α : ℂ) ^ 2 - α) + q ^ (n + 1)‖ ≤ (α ^ 2 - α) + ‖q‖ ^ (n + 1) := by
        calc ‖((α : ℂ) ^ 2 - α) + q ^ (n + 1)‖ ≤ ‖(α : ℂ) ^ 2 - α‖ + ‖q ^ (n + 1)‖ := norm_add_le _ _
          _ = (α ^ 2 - α) + ‖q‖ ^ (n + 1) := by rw [e651_norm_k α hα, norm_pow]
      calc ‖1 * x + (((α : ℂ) ^ 2 - α) + q ^ (n + 1)) * y‖
          ≤ ‖x‖ + ‖((α : ℂ) ^ 2 - α) + q ^ (n + 1)‖ * ‖y‖ := by
            rw [one_mul]
            exact (norm_add_le _ _).trans (le_of_eq (by rw [norm_mul]))
        _ ≤ α ^ (n + 1) * e651M q n + ((α ^ 2 - α) + ‖q‖ ^ (n + 1)) * (α ^ n * e651M q n) := by
            apply add_le_add hx
            exact mul_le_mul hc hy (norm_nonneg _)
              (by linarith [pow_nonneg (norm_nonneg q) (n + 1)])
        _ = α ^ n * e651M q n * (α ^ 2 + ‖q‖ ^ (n + 1)) := by ring
        _ ≤ α ^ n * e651M q n * (α ^ 2 * (1 + ‖q‖ ^ n)) :=
            mul_le_mul_of_nonneg_left (by linarith) hP
        _ = α ^ (n + 1 + 1) * e651M q (n + 1) := by rw [hMstep]; ring
    rw [e651S_step]
    simp only
    have hpow : α ^ (n + 1) * e651M q n ≤ α ^ (n + 1) * e651M q (n + 1) :=
      mul_le_mul_of_nonneg_left hMle (pow_nonneg hα0 _)
    exact ⟨hstep _ _ h1 h2, h1.trans hpow, hstep _ _ h3 h4, h3.trans hpow⟩

theorem e651M_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, e651M q n ≤ C := by
  have hs' : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs : Summable (fun n : ℕ => ‖(‖q‖ ^ n : ℝ)‖) := hs'.norm
  have hm : Tendsto (e651M q) atTop (𝓝 (∏' j : ℕ, (1 + ‖q‖ ^ j))) :=
    (multipliable_one_add_of_summable hs).tendsto_prod_tprod_nat
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto (e651M q) hm).exists_norm_le
  have hh (n : ℕ) : e651M q n ≤ C := by
    have h := hC _ ⟨n, rfl⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (e651M_nonneg q n)] at h
    exact h
  exact ⟨C, (e651M_nonneg q 0).trans (hh 0), hh⟩

/-- `‖Xₙ / αⁿ‖ ≤ α C` for both left continuants. -/
theorem e651_normalized_bound (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ B : ℝ, (∀ n, ‖(e651S α q n).1.2 / (α : ℂ) ^ n‖ ≤ B) ∧
      (∀ n, ‖(e651S α q n).2.2 / (α : ℂ) ^ n‖ ≤ B) := by
  obtain ⟨C, hC0, hC⟩ := e651M_bound q hq
  have hα0 : 0 < α := by linarith
  have key (z : ℂ) (n : ℕ) (hz : ‖z‖ ≤ α ^ (n + 1) * e651M q n) : ‖z / (α : ℂ) ^ n‖ ≤ α * C := by
    have hpow : (0 : ℝ) < α ^ n := pow_pos hα0 n
    rw [norm_div, e651_norm_alpha_pow α hα, div_le_iff₀ hpow]
    calc ‖z‖ ≤ α ^ (n + 1) * e651M q n := hz
      _ ≤ α ^ (n + 1) * C := mul_le_mul_of_nonneg_left (hC n) (pow_nonneg hα0.le _)
      _ = α * C * α ^ n := by ring
  exact ⟨α * C, fun n => key _ n (e651S_bound α hα q hq n).1,
    fun n => key _ n (e651S_bound α hα q hq n).2.2.1⟩

/-- The left invariant in normalized form: with `xₙ = Xₙ/αⁿ` and `Hₘ = αᵐ Tₘ`,
`xₙ₊₁ Hₙ₊₂ + (ρ + l qⁿ⁺²) xₙ Hₙ₊₃ = α T_s` (N12). -/
theorem e651_inv_normalized (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ((e651S α q (n + 1)).1.2 / (α : ℂ) ^ (n + 1) * e651H α q (n + 2) +
        ((1 - (α : ℂ)⁻¹) + ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2)) * ((e651S α q n).1.2 / (α : ℂ) ^ n) *
          e651H α q (n + 3) = (α : ℂ) * e651T α q 0) ∧
    ((e651S α q (n + 1)).2.2 / (α : ℂ) ^ (n + 1) * e651H α q (n + 2) +
        ((1 - (α : ℂ)⁻¹) + ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2)) * ((e651S α q n).2.2 / (α : ℂ) ^ n) *
          e651H α q (n + 3) = (α : ℂ) * e651T α q 1) := by
  have ha := e651_alpha_ne α hα
  obtain ⟨hA, hB⟩ := e651_F5 α hα q hq (n + 1)
  have h11 : (e651S α q (n + 1)).1.1 = (e651S α q n).1.2 := by rw [e651S_step]
  have h21 : (e651S α q (n + 1)).2.1 = (e651S α q n).2.2 := by rw [e651S_step]
  rw [h11, show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at hA
  rw [h21, show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega] at hB
  simp only [e651T] at hA hB ⊢
  constructor
  · rw [← hA]
    field_simp
    ring
  · rw [← hB]
    field_simp
    ring

/-- From the normalized invariant: `xₙ₊₁ + ρ xₙ → c`. -/
theorem e651_F7 (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (x : ℕ → ℂ) (c : ℂ) (B : ℝ)
    (hB : ∀ n, ‖x n‖ ≤ B)
    (hinv : ∀ n, x (n + 1) * e651H α q (n + 2) +
      ((1 - (α : ℂ)⁻¹) + ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2)) * x n * e651H α q (n + 3) = c) :
    Tendsto (fun n => x (n + 1) + (1 - (α : ℂ)⁻¹) * x n) atTop (𝓝 c) := by
  have hb := e651_hb _ q (e651_rho_norm α hα) hq
  have hH : Tendsto (fun m => e651H α q m) atTop (𝓝 1) :=
    ch6G_tail_tendsto (1 - (α : ℂ)⁻¹) (((α : ℂ) ^ 2)⁻¹) q hq hb
  have hH2 : Tendsto (fun n => e651H α q (n + 2) - 1) atTop (𝓝 0) := by
    have h := (hH.comp (tendsto_add_atTop_nat 2)).sub (tendsto_const_nhds (x := (1 : ℂ)))
    rw [sub_self] at h
    exact h
  have hH3' : Tendsto (fun n => e651H α q (n + 3)) atTop (𝓝 1) :=
    hH.comp (tendsto_add_atTop_nat 3)
  have hH3 : Tendsto (fun n => e651H α q (n + 3) - 1) atTop (𝓝 0) := by
    have h := hH3'.sub (tendsto_const_nhds (x := (1 : ℂ)))
    rw [sub_self] at h
    exact h
  have hqpow : Tendsto (fun n => ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2)) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp
      (tendsto_add_atTop_nat 2)).const_mul (((α : ℂ) ^ 2)⁻¹)
    rw [mul_zero] at h
    exact h
  have hmain : Tendsto (fun n => x (n + 1) * e651H α q (n + 2) +
      ((1 - (α : ℂ)⁻¹) + ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2)) * x n * e651H α q (n + 3))
      atTop (𝓝 c) :=
    tendsto_const_nhds.congr (fun n => (hinv n).symm)
  have h1 : Tendsto (fun n => x (n + 1) * (e651H α q (n + 2) - 1)) atTop (𝓝 0) :=
    e652_tendsto_mul_zero_of_bounded hH2 B (fun n => hB (n + 1))
  have h2 : Tendsto (fun n => (1 - (α : ℂ)⁻¹) * x n * (e651H α q (n + 3) - 1)) atTop (𝓝 0) := by
    have h := (e652_tendsto_mul_zero_of_bounded hH3 B hB).const_mul (1 - (α : ℂ)⁻¹)
    rw [mul_zero] at h
    exact Tendsto.congr (fun n => by ring) h
  have h3 : Tendsto (fun n => ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2) * x n * e651H α q (n + 3))
      atTop (𝓝 0) := by
    have hprod : Tendsto (fun n => x n * (((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2))) atTop (𝓝 0) :=
      e652_tendsto_mul_zero_of_bounded hqpow B hB
    have h := hprod.mul hH3'
    rw [zero_mul] at h
    exact Tendsto.congr (fun n => by ring) h
  have herr : Tendsto (fun n => x (n + 1) * (e651H α q (n + 2) - 1) +
      (1 - (α : ℂ)⁻¹) * x n * (e651H α q (n + 3) - 1) +
      ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 2) * x n * e651H α q (n + 3)) atTop (𝓝 0) := by
    have h := (h1.add h2).add h3
    rw [add_zero, add_zero] at h
    exact h
  have h := hmain.sub herr
  rw [sub_zero] at h
  exact Tendsto.congr (fun n => by ring) h

/-- The normalized left continuants converge: `Xₙ/αⁿ → α T_s/(1 + ρ)` (N12). -/
theorem e651_left_limits (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n => (e651S α q n).1.2 / (α : ℂ) ^ n) atTop
        (𝓝 ((α : ℂ) * e651T α q 0 / (1 + (1 - (α : ℂ)⁻¹)))) ∧
    Tendsto (fun n => (e651S α q n).2.2 / (α : ℂ) ^ n) atTop
        (𝓝 ((α : ℂ) * e651T α q 1 / (1 + (1 - (α : ℂ)⁻¹)))) := by
  obtain ⟨B, hBx, hBy⟩ := e651_normalized_bound α hα q hq
  constructor
  · exact e652_F8 (1 - (α : ℂ)⁻¹) _ (e651_rho_norm α hα) _
      (e651_F7 α hα q hq _ _ B hBx (fun n => (e651_inv_normalized α hα q hq n).1))
  · exact e652_F8 (1 - (α : ℂ)⁻¹) _ (e651_rho_norm α hα) _
      (e651_F7 α hα q hq _ _ B hBy (fun n => (e651_inv_normalized α hα q hq n).2))

theorem e651R_step (α : ℝ) (q : ℂ) (n : ℕ) :
    e651R α q (n + 1) =
      (((e651R α q n).1.2,
        ((α : ℂ) + (α - 1) * q ^ (n + 1)) * (e651R α q n).1.2 + q ^ (n + 1) * (e651R α q n).1.1),
       ((e651R α q n).2.2,
        ((α : ℂ) + (α - 1) * q ^ (n + 1)) * (e651R α q n).2.2 + q ^ (n + 1) * (e651R α q n).2.1)) := by
  simp only [e651R, ch6Continuants, Nat.succ_ne_zero, if_false]

theorem e651R'_step (α : ℝ) (q : ℂ) (n : ℕ) :
    e651R' α q (n + 1) =
      (((e651R' α q n).1.2,
        (1 + (1 - (α : ℂ)⁻¹) * q ^ (n + 1)) * (e651R' α q n).1.2 +
          ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 1) * (e651R' α q n).1.1),
       ((e651R' α q n).2.2,
        (1 + (1 - (α : ℂ)⁻¹) * q ^ (n + 1)) * (e651R' α q n).2.2 +
          ((α : ℂ) ^ 2)⁻¹ * q ^ (n + 1) * (e651R' α q n).2.1)) := by
  simp only [e651R', ch6Continuants, Nat.succ_ne_zero, if_false]

/-- Scaling between the right fraction and its normalized form (N3):
`Aₙ = αⁿ⁺¹ A'ₙ`, `Bₙ = αⁿ B'ₙ`. -/
theorem e651_F1 (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (n : ℕ) :
    (e651R α q n).1.2 = (α : ℂ) ^ (n + 1) * (e651R' α q n).1.2 ∧
    (e651R α q n).2.2 = (α : ℂ) ^ n * (e651R' α q n).2.2 := by
  have ha := e651_alpha_ne α hα
  have hmain : ∀ n, (e651R α q n).1.1 = (α : ℂ) ^ n * (e651R' α q n).1.1 ∧
      (e651R α q n).1.2 = (α : ℂ) ^ (n + 1) * (e651R' α q n).1.2 ∧
      (e651R α q n).2.1 = (α : ℂ) ^ n * (α : ℂ)⁻¹ * (e651R' α q n).2.1 ∧
      (e651R α q n).2.2 = (α : ℂ) ^ n * (e651R' α q n).2.2 := by
    intro n
    induction n with
    | zero =>
      simp [e651R, e651R', ch6Continuants]
    | succ n ih =>
      obtain ⟨h11, h12, h21, h22⟩ := ih
      rw [e651R_step α q n, e651R'_step α q n]
      simp only
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h12]
      · rw [h12, h11]
        field_simp
        ring
      · rw [h22, show (α : ℂ) ^ (n + 1) * (α : ℂ)⁻¹ = (α : ℂ) ^ n by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ ha, mul_one]]
      · rw [h22, h21]
        field_simp
        ring
  exact ⟨(hmain n).2.1, (hmain n).2.2.2⟩

/-- The normalized right continuants converge: `Aₙ/αⁿ → α W G(l)`, `Bₙ/αⁿ → W G(lq)`. -/
theorem e651_right_limits (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ W : ℂ, W ≠ 0 ∧
      Tendsto (fun n => (e651R α q n).1.2 / (α : ℂ) ^ n) atTop
        (𝓝 (W * ((α : ℂ) * e651G α q (((α : ℂ) ^ 2)⁻¹)))) ∧
      Tendsto (fun n => (e651R α q n).2.2 / (α : ℂ) ^ n) atTop
        (𝓝 (W * e651G α q (((α : ℂ) ^ 2)⁻¹ * q))) := by
  have ha := e651_alpha_ne α hα
  obtain ⟨W, hW, -, hA, hB⟩ := ch6_continuants_tendsto (1 - (α : ℂ)⁻¹) (((α : ℂ) ^ 2)⁻¹) q hq
    (e651_hb _ q (e651_rho_norm α hα) hq)
  have hA' : Tendsto (fun n => (e651R' α q n).1.2) atTop
      (𝓝 (W * e651G α q (((α : ℂ) ^ 2)⁻¹))) := hA
  have hB' : Tendsto (fun n => (e651R' α q n).2.2) atTop
      (𝓝 (W * e651G α q (((α : ℂ) ^ 2)⁻¹ * q))) := hB
  refine ⟨W, hW, ?_, ?_⟩
  · have h : Tendsto (fun n => (α : ℂ) * (e651R' α q n).1.2) atTop
        (𝓝 (W * ((α : ℂ) * e651G α q (((α : ℂ) ^ 2)⁻¹)))) := by
      convert hA'.const_mul (α : ℂ) using 2
      ring
    refine Tendsto.congr (fun n => ?_) h
    rw [eq_div_iff (pow_ne_zero n ha), (e651_F1 α hα q n).1, pow_succ]
    ring
  · refine Tendsto.congr (fun n => ?_) hB'
    rw [eq_div_iff (pow_ne_zero n ha), (e651_F1 α hα q n).2]
    ring

/-- Both continued fractions converge in the Riemann sphere to the same point. -/
theorem e651_sphere (α : ℝ) (hα : 1 ≤ α) (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ w : OnePoint ℂ,
      Tendsto (ch6SphereConvergent (fun n => ((α : ℂ) ^ 2 - α) + q ^ n) (fun _ => 1)) atTop (𝓝 w) ∧
      Tendsto (ch6SphereConvergent (fun n => q ^ n)
        (fun n => if n = 0 then (α : ℂ) else α + (α - 1) * q ^ n)) atTop (𝓝 w) := by
  have ha := e651_alpha_ne α hα
  have hpow : ∀ n : ℕ, (α : ℂ) ^ n ≠ 0 := fun n => pow_ne_zero n ha
  set g0 : ℂ := e651G α q (((α : ℂ) ^ 2)⁻¹) with hg0
  set g1 : ℂ := e651G α q (((α : ℂ) ^ 2)⁻¹ * q) with hg1
  have hadj : g0 ≠ 0 ∨ g1 ≠ 0 :=
    ch6G_adjacent_ne_zero (1 - (α : ℂ)⁻¹) (((α : ℂ) ^ 2)⁻¹) q hq
      (e651_hb _ q (e651_rho_norm α hα) hq) (inv_ne_zero (pow_ne_zero 2 ha)) hq0
  have hadj' : (α : ℂ) * g0 ≠ 0 ∨ g1 ≠ 0 := by
    rcases hadj with h | h
    · exact Or.inl (mul_ne_zero ha h)
    · exact Or.inr h
  have hT0 : e651T α q 0 = g0 := by
    simp only [e651T, e651H, pow_zero, inv_one, one_mul, mul_one, hg0]
  have hT1 : (α : ℂ) * e651T α q 1 = g1 := by
    simp only [e651T, e651H, pow_one, hg1]
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have h1ρ : (1 + (1 - (α : ℂ)⁻¹)) ≠ 0 := by
    intro h
    have hρ := e651_rho_norm α hα
    rw [show (1 - (α : ℂ)⁻¹) = -1 by linear_combination h, norm_neg, norm_one] at hρ
    exact lt_irrefl _ hρ
  refine ⟨if (α : ℂ) * g0 = 0 then OnePoint.infty else ((g1 / ((α : ℂ) * g0) : ℂ) : OnePoint ℂ),
    ?_, ?_⟩
  · obtain ⟨hx, hy⟩ := e651_left_limits α hα q hq
    set s : ℂ := (1 + (1 - (α : ℂ)⁻¹))⁻¹ with hs
    have hs0 : s ≠ 0 := inv_ne_zero h1ρ
    have hx' : Tendsto (fun n => (e651S α q n).1.2 / (α : ℂ) ^ n) atTop
        (𝓝 (s * ((α : ℂ) * g0))) := by
      rw [show s * ((α : ℂ) * g0) = (α : ℂ) * e651T α q 0 / (1 + (1 - (α : ℂ)⁻¹)) by
        rw [hT0, hs]; ring]
      exact hx
    have hy' : Tendsto (fun n => (e651S α q n).2.2 / (α : ℂ) ^ n) atTop
        (𝓝 (s * g1)) := by
      rw [show s * g1 = (α : ℂ) * e651T α q 1 / (1 + (1 - (α : ℂ)⁻¹)) by
        rw [← hT1, hs]; ring]
      exact hy
    have hne : s * ((α : ℂ) * g0) ≠ 0 ∨ s * g1 ≠ 0 := by
      rcases hadj' with h | h
      · exact Or.inl (mul_ne_zero hs0 h)
      · exact Or.inr (mul_ne_zero hs0 h)
    have h := ch6SphereConvergent_tendsto_of_scaled (fun n => ((α : ℂ) ^ 2 - α) + q ^ n)
      (fun _ => 1) (fun n => (α : ℂ) ^ n) hpow hx' hy' hne
    rw [sphere_ratio_smul s _ _ hs0] at h
    exact h
  · obtain ⟨W, hW, hA, hB⟩ := e651_right_limits α hα q hq
    have hne : W * ((α : ℂ) * g0) ≠ 0 ∨ W * g1 ≠ 0 := by
      rcases hadj' with h | h
      · exact Or.inl (mul_ne_zero hW h)
      · exact Or.inr (mul_ne_zero hW h)
    have h := ch6SphereConvergent_tendsto_of_scaled (fun n => q ^ n)
      (fun n => if n = 0 then (α : ℂ) else α + (α - 1) * q ^ n) (fun n => (α : ℂ) ^ n) hpow hA hB hne
    rw [sphere_ratio_smul W _ _ hW] at h
    exact h

end RamanujanLostNotebook.PartI


