-- Prove2me | Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
-- name    : Young_Hybrid_SmoothWeight
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:33:42.932211+00:00
-- url     : https://prove2.me/theorems/f1dd6537-ab85-5c8d-bbfc-ff4077620806
-- title:
--   Young hybrid large sieve: SmoothWeight definitions
-- statement:
--   Definitions for module `SmoothWeight` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.YWeight`: Young's weight $w$: smooth, nonnegative, $\ge  1$ on $[1/2, 1]$, supported in $(1/4, 2)$.
--   - `Young.Hybrid.moduliW`: The moduli $1 \le  q \le  2Q$ (where $w(q/Q)$ can be nonzero).
--   - `Young.Hybrid.smoothG`: The integrand of Young's smooth sum $S$.
--   - `Young.Hybrid.smoothSum`: Young's smooth sum $S(Q, k, T, N; \alpha )$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/SmoothWeight.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# The smoothed form of `Δ₂` (start of Young's Section 5.2)

Young majorizes `Δ₂` by the smooth sum

`S = ∫ w(|t|/T) ∑_q w(q/Q) ∑*_{ψ mod qk} (qk/φ(qk)) |∑ α_{a,b} ψ(a) \bar ψ(b) (a/b)^{it}|² dt`,

with `w` smooth, `w ≥ 1` on `[1/2, 1]` and `w = 0` outside `(1/4, 2)`. A weight exists
(`exists_yWeight`, from Mathlib's smooth bump functions), and `youngSum2 ≤ smoothSum`
(`youngSum2_le_smoothSum`), so bounds for `S` give bounds for `Δ₂`.

We put `|t|` in `w(|t|/T)` so that both signs of `t` are covered, matching the dyadic range
`T/2 ≤ |t| ≤ T` of our norms.
-/

open Finset MeasureTheory

namespace Young.Hybrid

/-- Young's weight `w`: smooth, nonnegative, `≥ 1` on `[1/2, 1]`, supported in `(1/4, 2)`. -/
structure YWeight where
  w : ℝ → ℝ
  smooth : ContDiff ℝ (⊤ : ℕ∞) w
  nonneg : ∀ x, 0 ≤ w x
  one_le : ∀ x, 1 / 2 ≤ x → x ≤ 1 → 1 ≤ w x
  supp : ∀ x, w x ≠ 0 → 1 / 4 < x ∧ x < 2





/-- The moduli `1 ≤ q ≤ 2Q` (where `w(q/Q)` can be nonzero). -/
noncomputable def moduliW (Q : ℝ) : Finset ℕ := Icc 1 ⌊2 * Q⌋₊

open scoped Classical in
/-- The integrand of Young's smooth sum `S`. -/
noncomputable def smoothG (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    ℝ :=
  w.w (|t| / T) * ∑ q ∈ moduliW Q, w.w (q / Q) *
    ∑ ψ : DirichletCharacter ℂ (q * k) with ψ.IsPrimitive,
      ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2

/-- Young's smooth sum `S(Q, k, T, N; α)`. -/
noncomputable def smoothSum (w : YWeight) (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) : ℝ :=
  ∫ t, smoothG w Q k T N α t



















end Young.Hybrid


