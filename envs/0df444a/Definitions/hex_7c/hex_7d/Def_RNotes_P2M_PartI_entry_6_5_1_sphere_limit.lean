-- Prove2me | Definitions.hex_7c.hex_7d.Def_RNotes_P2M_PartI_entry_6_5_1_sphere_limit
-- name    : RNotes_P2M_PartI_entry_6_5_1_sphere_limit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T04:48:09.636567+00:00
-- url     : https://prove2.me/theorems/7c7d9408-27c6-5b43-94ad-d4bce309c5dd
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_6_5_1_sphere_limit
-- statement:
--   Support module `RNotes.P2M.PartI.entry_6_5_1_sphere_limit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_6_5_1_sphere_limit of the rnote repository at 10b23165.

import Definitions.hex_40.hex_54.Def_RamanujanLostNotebook_PartI_ch06_ch6SphereConvergent
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Limits of ratios in the Riemann sphere

If `aₙ → a` and `bₙ → b` in `ℂ` with `(a, b) ≠ (0, 0)`, then the points `bₙ/aₙ` of `OnePoint ℂ`
(with `∞` when `aₙ = 0`) converge to `b/a` (with `∞` when `a = 0`). Applied to continuants divided
by a common nonzero normaliser, this gives convergence of `ch6SphereConvergent`.
-/

namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology

/-- The ratio `bₙ/aₙ` in `OnePoint ℂ` converges to the ratio of the limits when these limits are not
both zero. -/
theorem sphere_ratio_tendsto {a b : ℕ → ℂ} {a₀ b₀ : ℂ} (ha : Tendsto a atTop (𝓝 a₀))
    (hb : Tendsto b atTop (𝓝 b₀)) (hne : a₀ ≠ 0 ∨ b₀ ≠ 0) :
    Tendsto (fun n => if a n = 0 then (OnePoint.infty : OnePoint ℂ) else ((b n / a n : ℂ) : OnePoint ℂ))
      atTop (𝓝 (if a₀ = 0 then (OnePoint.infty : OnePoint ℂ) else ((b₀ / a₀ : ℂ) : OnePoint ℂ))) := by
  by_cases h0 : a₀ = 0
  · rw [if_pos h0]
    have hb0 : b₀ ≠ 0 := hne.resolve_left (not_not.mpr h0)
    have hbpos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb0
    rw [tendsto_nhds]
    intro s hs hinf
    have hK := (OnePoint.isOpen_iff_of_mem hinf).mp hs
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hK.2.isBounded
    have hbn : ∀ᶠ n in atTop, ‖b₀‖ / 2 < ‖b n‖ :=
      hb.norm.eventually (lt_mem_nhds (by linarith))
    have han : ∀ᶠ n in atTop, ‖a n‖ * (|C| + 1) < ‖b₀‖ / 2 := by
      have h1 : Tendsto (fun n => ‖a n‖ * (|C| + 1)) atTop (𝓝 0) := by
        have h := ha.norm.mul_const (|C| + 1)
        rw [h0, norm_zero, zero_mul] at h
        exact h
      exact h1.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hbn, han] with n h1 h2
    simp only [Set.mem_preimage]
    by_cases hz : a n = 0
    · rw [if_pos hz]
      exact hinf
    · rw [if_neg hz]
      by_contra hmem
      have hin : b n / a n ∈ ((↑) ⁻¹' s : Set ℂ)ᶜ := hmem
      have hle := hC _ hin
      have hapos : 0 < ‖a n‖ := norm_pos_iff.mpr hz
      rw [norm_div, div_le_iff₀ hapos] at hle
      have hCa : C * ‖a n‖ ≤ |C| * ‖a n‖ := mul_le_mul_of_nonneg_right (le_abs_self C) hapos.le
      nlinarith
  · rw [if_neg h0]
    have hev : ∀ᶠ n in atTop, a n ≠ 0 := ha.eventually_ne h0
    have hc := (OnePoint.continuous_coe.tendsto (b₀ / a₀)).comp (hb.div ha h0)
    refine hc.congr' ?_
    filter_upwards [hev] with n hn
    rw [if_neg hn]
    rfl

/-- Scaling both coordinates by a nonzero factor does not change the ratio point. -/
theorem sphere_ratio_smul (s a b : ℂ) (hs : s ≠ 0) :
    (if s * a = 0 then (OnePoint.infty : OnePoint ℂ) else ((s * b / (s * a) : ℂ) : OnePoint ℂ)) =
      (if a = 0 then (OnePoint.infty : OnePoint ℂ) else ((b / a : ℂ) : OnePoint ℂ)) := by
  by_cases ha : a = 0
  · rw [if_pos (by rw [ha, mul_zero]), if_pos ha]
  · rw [if_neg (mul_ne_zero hs ha), if_neg ha]
    congr 1
    field_simp

/-- Convergence of a continued fraction in the Riemann sphere from the convergence of its two
continuants after division by a common nonzero normaliser. -/
theorem ch6SphereConvergent_tendsto_of_scaled (u d c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0) {a₀ b₀ : ℂ}
    (ha : Tendsto (fun n => (ch6Continuants u d n).1.2 / c n) atTop (𝓝 a₀))
    (hb : Tendsto (fun n => (ch6Continuants u d n).2.2 / c n) atTop (𝓝 b₀))
    (hne : a₀ ≠ 0 ∨ b₀ ≠ 0) :
    Tendsto (ch6SphereConvergent u d) atTop
      (𝓝 (if a₀ = 0 then (OnePoint.infty : OnePoint ℂ) else ((b₀ / a₀ : ℂ) : OnePoint ℂ))) := by
  refine (sphere_ratio_tendsto ha hb hne).congr (fun n => ?_)
  unfold ch6SphereConvergent
  by_cases hA : (ch6Continuants u d n).1.2 = 0
  · rw [if_pos hA, if_pos (by rw [hA, zero_div])]
  · rw [if_neg hA, if_neg (div_ne_zero hA (hc n))]
    congr 1
    field_simp
    rw [mul_div_assoc, div_self (hc n), mul_one]

end RamanujanLostNotebook.PartI


