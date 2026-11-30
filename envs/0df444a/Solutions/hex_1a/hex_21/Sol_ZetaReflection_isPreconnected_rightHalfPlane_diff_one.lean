-- Prove2me | solution 1 for ZetaReflection.isPreconnected_rightHalfPlane_diff_one
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:52:35.057112+00:00
-- url     : https://prove2.me/submissions/45fe1d2e-602b-47b0-ae60-9285a0ef2de9

import Definitions.hex_59.hex_c4.Def_ArdaRH65K_Turing121_EMZeta
import Definitions.hex_05.hex_15.Def_ArdaRH65K_Turing121_EMZetaComplex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ZetaValues

/-  EMZetaComplex.lean -- A2 Theorem 1, E-track: the COMPLEX Euler-Maclaurin representation of ζ
    and its K=1 analytic continuation into the critical strip.

    Builds on `EMZeta.lean` (real-s EM chain, Parts A-D', kernel-clean).  This file is the
    complex lift and the analytic continuation:

      E1.  `em_unit_step_cpow`   -- one-step EM over [m,m+1] for a ℂ-valued C¹ function.
           `em_cpow_partial`      -- finite-N EM for `f x = (x:ℂ)^(-s)`, s : ℂ, on [1,N].
      E2.  `em_zeta_cpow`         -- N→∞ complex representation, valid Re s > 1, tied to riemannZeta.
      E3.  `em_zeta_strip`        -- K=1 analytic continuation to 0 < Re s (s ≠ 1) with explicit
                                     remainder bound (THE PRIZE — covers the critical strip).
      E4.  `em_zeta_strip_enclosure` -- evaluator-facing finite-sum + explicit-tail enclosure shape.

    Only fully-proven, sorry-free lemmas live here.  General-K (K ≥ 2) stays in EMZetaWip.lean.

    conjecture1_proved = False.  This is a classical analysis lemma (Euler-Maclaurin + identity
    theorem), NOT a proof of RH.
-/




open MeasureTheory intervalIntegral Set Filter Topology Complex
open scoped Real

section
namespace ZetaReflection
end ZetaReflection
open ZetaReflection

/-! ## E1a. One-step Euler-Maclaurin over a unit cell, ℂ-valued integrand.

    Direct lift of `em_unit_step`: the saw antiderivative `w x = x - m - 1/2` is real, cast to ℂ,
    and the IBP `intervalIntegral.integral_deriv_mul_eq_sub` runs in the `NormedRing ℂ`. -/



/-! ## E1b. Summed complex EM over an integer window, and the partial-ζ identity.

    Lift of `euler_maclaurin_one_window` to ℂ-valued `f`.  The telescoping and per-cell
    integrability arguments are identical to the real proof; the trapezoid bookkeeping is over ℂ. -/









/-! ## E2. The `N → ∞` complex representation for `Re s > 1`, tied to `riemannZeta`.

    Lift of `em_zeta_real` (Part D').  The three limits: partial sum → tsum (`summable_one_div_
    nat_cpow`), the two finite integrals → improper (`intervalIntegral_tendsto_integral_Ioi`),
    endpoint `N^{-s} → 0` (norm → 0).  Then `zeta_eq_tsum_one_div_nat_cpow` ties it to `ζ`. -/









/-! ## E3. K=1 analytic continuation into the critical strip (THE PRIZE).

    Define the EM closed form on `{Re s > 0}`:
        emZetaRemainder s := ∫_1^∞ (sawBernoulli 1 x)·(−s·x^{−s−1})   -- converges for Re s > 0
        emZetaClosed s     := 1/(s−1) + 1/2 + emZetaRemainder s
    For `Re s > 1`, `∫_1^∞ x^{−s} = 1/(s−1)` and `1^{−s} = 1`, so `emZetaClosed s = riemannZeta s`
    (from `em_zeta_cpow_riemannZeta`).  Both `riemannZeta` and `emZetaClosed` are analytic on
    `{Re s > 0} \ {1}`, agree on the open set `{Re s > 1}` (which has accumulation points in the
    larger strip), so by the identity theorem they agree on all of `{Re s > 0} \ {1}`.  That is
    `em_zeta_strip`, which covers the whole critical strip. -/











/-! ### E3 helpers for the analytic continuation. -/











/-! ### The critical-strip half-plane, slit at `1`, is preconnected. -/




theorem solution :
    IsPreconnected (rightHalfPlane \ {1}) := by
  have hHconv : Convex ℝ rightHalfPlane := convex_halfSpace_re_gt 0
  -- Four convex pieces.
  set U₁ : Set ℂ := rightHalfPlane ∩ {s : ℂ | 0 < s.im} with hU₁
  set U₂ : Set ℂ := rightHalfPlane ∩ {s : ℂ | s.im < 0} with hU₂
  set U₃ : Set ℂ := rightHalfPlane ∩ {s : ℂ | s.re < 1} with hU₃
  set U₄ : Set ℂ := rightHalfPlane ∩ {s : ℂ | 1 < s.re} with hU₄
  have pc₁ : IsPathConnected U₁ :=
    (hHconv.inter (convex_halfSpace_im_gt 0)).isPathConnected ⟨1 + I, by
      constructor <;> simp [rightHalfPlane]⟩
  have pc₂ : IsPathConnected U₂ :=
    (hHconv.inter (convex_halfSpace_im_lt 0)).isPathConnected ⟨1 - I, by
      constructor <;> simp [rightHalfPlane]⟩
  have pc₃ : IsPathConnected U₃ :=
    (hHconv.inter (convex_halfSpace_re_lt 1)).isPathConnected ⟨1/2, by
      constructor <;> simp [rightHalfPlane] <;> norm_num⟩
  have pc₄ : IsPathConnected U₄ :=
    (hHconv.inter (convex_halfSpace_re_gt 1)).isPathConnected ⟨2, by
      constructor <;> simp [rightHalfPlane] <;> norm_num⟩
  -- Shared points to chain: (U₃∪U₄ region) ∪ (U₁) ∪ (U₂).
  -- First glue U₃ and U₁ via 1/2 + I; then that with U₂ via 1/2 - I; then with U₄ via 2 - I... but
  -- U₄ meets U₂ via 2 - I.  Chain: ((U₃ ∪ U₁) ∪ U₂) ∪ U₄.
  have g31 : IsPathConnected (U₃ ∪ U₁) :=
    pc₃.union pc₁ ⟨1/2 + I, by
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [rightHalfPlane] <;> norm_num⟩
  have g312 : IsPathConnected ((U₃ ∪ U₁) ∪ U₂) :=
    g31.union pc₂ ⟨1/2 - I, by
      refine ⟨Or.inl ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [rightHalfPlane] <;> norm_num⟩
  have g3124 : IsPathConnected (((U₃ ∪ U₁) ∪ U₂) ∪ U₄) :=
    g312.union pc₄ ⟨2 - I, by
      refine ⟨Or.inr ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [rightHalfPlane] <;> norm_num⟩
  -- The union equals `H \ {1}`.
  have hcover : ((U₃ ∪ U₁) ∪ U₂) ∪ U₄ = rightHalfPlane \ {1} := by
    ext z
    simp only [hU₁, hU₂, hU₃, hU₄, Set.mem_union, Set.mem_inter_iff, Set.mem_diff,
      Set.mem_singleton_iff, Set.mem_setOf_eq, rightHalfPlane]
    constructor
    · rintro (((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) | ⟨hz, _⟩) <;>
        exact ⟨hz, by
          rintro rfl <;> simp_all⟩
    · rintro ⟨hz, hz1⟩
      by_cases him : z.im = 0
      · -- on real axis, re ≠ 1
        have hre1 : z.re ≠ 1 := by
          intro h; exact hz1 (by apply Complex.ext <;> simp [h, him])
        rcases lt_or_gt_of_ne hre1 with h | h
        · exact Or.inl (Or.inl (Or.inl ⟨hz, h⟩))
        · exact Or.inr ⟨hz, h⟩
      · rcases lt_or_gt_of_ne him with h | h
        · exact Or.inl (Or.inr ⟨hz, h⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hz, h⟩))
  rw [← hcover]
  exact g3124.isConnected.isPreconnected
