-- Prove2me | solution 1 for Young.Hybrid.lam1_mul_conj
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:41:27.059459+00:00
-- url     : https://prove2.me/submissions/92e6b5e3-e81e-4ff4-94a1-117547e2a2ca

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
# Orthogonality and the diagonal (first steps of Young's Proposition 5.5)

* `sum_char_mul_conj`: `∑_{ψ mod m} ψ(u) \bar ψ(v) = φ(m) 1[(v, m) = 1, u ≡ v (mod m)]`.
* `sum_norm_sq_lam1`: expanding `∑_{ψ mod m} |∑ α_{a,b} λ_{ψ,t}(a, b)|²` by orthogonality, which
  leaves the pairs with `a₁b₂ ≡ a₂b₁ (mod m)`, weighted by `(a₁b₂/(a₂b₁))^{it}`.
* `eq_of_mul_eq`: on coprime pairs, `a₁b₂ = a₂b₁` forces `(a₁, b₁) = (a₂, b₂)`, so the diagonal
  `a₁b₂ = a₂b₁` of Young's (5.26) is exactly `x = y`.
* `sum_norm_sq_lam1_diag`: the diagonal part is `φ(m) ∑_{(ab, m) = 1} |α_{a,b}|²`.
-/

open Finset

namespace Young.Hybrid















end Young.Hybrid



open Finset
open Young
open Young.Hybrid

/-- `λ_{ψ,t}(x) \bar{λ_{ψ,t}(y)} = ψ(a₁b₂) \bar{ψ(a₂b₁)} e^{it(log a₁b₂ − log a₂b₁)}`. -/
theorem solution {m : ℕ} (ψ : DirichletCharacter ℂ m) (t : ℝ) {x y : ℕ × ℕ}
    (hx1 : 1 ≤ x.1) (hx2 : 1 ≤ x.2) (hy1 : 1 ≤ y.1) (hy2 : 1 ≤ y.2) :
    lam1 ψ t x * (starRingEnd ℂ) (lam1 ψ t y) =
      ψ (x.1 * y.2 : ℕ) * (starRingEnd ℂ) (ψ (y.1 * x.2 : ℕ)) *
        Complex.exp ((t * (Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)) : ℝ) *
          Complex.I) := by
  unfold lam1
  have hl : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Real.log (a * b : ℕ) = Real.log a + Real.log b :=
    fun a b ha hb ↦ by
      push_cast
      exact Real.log_mul (by positivity) (by positivity)
  rw [hl _ _ hx1 hy2, hl _ _ hy1 hx2]
  have e : Complex.exp ((t * (Real.log x.1 + Real.log y.2 - (Real.log y.1 + Real.log x.2)) : ℝ) *
      Complex.I) = Complex.exp ((t * (Real.log x.1 - Real.log x.2) : ℝ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((t * (Real.log y.1 - Real.log y.2) : ℝ) * Complex.I)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [e]
  simp only [Nat.cast_mul, map_mul, Complex.conj_conj]
  ring
