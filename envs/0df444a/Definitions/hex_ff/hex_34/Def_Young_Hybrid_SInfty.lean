-- Prove2me | Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
-- name    : Young_Hybrid_SInfty
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:45:27.701968+00:00
-- url     : https://prove2.me/theorems/ff34badd-8417-5342-8e4f-27f7b3d87641
-- title:
--   Young hybrid large sieve: SInfty definitions
-- statement:
--   Definitions for module `SInfty` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.wHat`: $W_T(L) = \int  w(|t|/T) e^{itL} dt$, the paper's $T ŵ(TL)$.
--   - `Young.Hybrid.orthCond`: The orthogonality condition $(a_2b_1, m) = 1$ and $a_1b_2 ≡ a_2b_1 (mod m)$.
--   - `Young.Hybrid.logRatio`: $log(a_1b_2) - log(a_2b_1)$.
--   - `Young.Hybrid.sInfTerm`: The $(x, y)$ term of $S_\infty $ for the modulus $m = qk$.
--   - `Young.Hybrid.offPlus`: $O₊$: the off-diagonal terms with $a_1b_2 > a_2b_1$.
--   - `Young.Hybrid.crossGcd`: $g = (a_1b_2, a_2b_1)$, which is $g_1g_2$ by Lemma A ($gcd_mul_cross$).
--   - `Young.Hybrid.crossDiff`: $D = m_1 - m_2 = (a_1b_2 - a_2b_1)/g$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SInfty.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# `S_∞`: orthogonality, the diagonal and the divisor switch (blueprint, Prop. 5.5, Steps 1–4)

`S_∞` is Young's smooth sum over *all* characters `ψ mod qk`. This file carries out the finite,
exact steps of the blueprint's treatment of `S_∞`.

* `wHat w T L = ∫ w(|t|/T) e^{itL} dt` (the paper's `T ŵ(TL)`), with `wHat_neg` (it is
  conjugated by `L ↦ −L`) and `norm_wHat_le` (it is at most `wHat w T 0 = ∫ w(|t|/T) dt`).
* **Step 1** (`smoothSumInf_eq`): by orthogonality,
  `S_∞ = ∑_q w(q/Q) qk ∑_{x, y} 1[(a₂b₁, qk) = 1, a₁b₂ ≡ a₂b₁ (qk)] α_x \bar α_y W(log a₁b₂ − log a₂b₁)`.
  The weight `qk/φ(qk)` cancels `φ(qk)` exactly.
* **Step 3, the diagonal (5.26)** (`smoothSumInf_diag_le`): the terms with `a₁b₂ = a₂b₁` are the
  terms `x = y`, and they contribute at most `(∑_q w(q/Q) qk) W(0) ‖α‖²`, which is `≪ Q²kT ‖α‖²`.
* **Step 4, sign symmetry** (`offDiag_eq_two_re`): the off-diagonal part is `2 Re O₊`, where `O₊`
  keeps the terms with `a₁b₂ > a₂b₁`.
* **The congruence simplifies** (`coprime_dvd_sub_iff`): with `u = g m₁`, `v = g m₂` and
  `(m₁, m₂) = 1`, the condition `(v, n) = 1 ∧ n ∣ u − v` is `(g, n) = 1 ∧ n ∣ m₁ − m₂`.
* **Möbius and the divisor switch** (`sum_moduli_eq_sum_r`): for `D = m₁ − m₂ > 0`, the sum over
  moduli `q` with `(q, g) = 1` and `qk ∣ D` becomes `∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D}` evaluated at
  `q = D/(kr)`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-! ### The Fourier weight `W(L) = ∫ w(|t|/T) e^{itL} dt` -/

/-- `W_T(L) = ∫ w(|t|/T) e^{itL} dt`, the paper's `T ŵ(TL)`. -/
noncomputable def wHat (w : YWeight) (T L : ℝ) : ℂ :=
  ∫ t : ℝ, (w.w (|t| / T) : ℂ) * Complex.exp ((t * L : ℝ) * Complex.I)



















/-! ### Step 1: orthogonality -/

/-- The orthogonality condition `(a₂b₁, m) = 1` and `a₁b₂ ≡ a₂b₁ (mod m)`. -/
def orthCond (m : ℕ) (x y : ℕ × ℕ) : Prop :=
  Nat.Coprime (y.1 * x.2) m ∧ ((x.1 * y.2 : ℕ) : ZMod m) = (y.1 * x.2 : ℕ)

/-- `log(a₁b₂) − log(a₂b₁)`. -/
noncomputable def logRatio (x y : ℕ × ℕ) : ℝ :=
  Real.log (x.1 * y.2 : ℕ) - Real.log (y.1 * x.2 : ℕ)

open scoped Classical in
/-- The `(x, y)` term of `S_∞` for the modulus `m = qk`. -/
noncomputable def sInfTerm (w : YWeight) (T : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) (x y : ℕ × ℕ) : ℂ :=
  if orthCond m x y then α x * conj (α y) * wHat w T (logRatio x y) else 0





/-! ### Steps 3–4: the diagonal and sign symmetry -/







open scoped Classical in
/-- `O₊`: the off-diagonal terms with `a₁b₂ > a₂b₁`. -/
noncomputable def offPlus (w : YWeight) (T N : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) : ℂ :=
  ∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then sInfTerm w T m α x y else 0











/-! ### The congruence condition, Möbius detection and the divisor switch -/







/-! ### Assembling the moduli sum for one off-diagonal pair -/



/-- `g = (a₁b₂, a₂b₁)`, which is `g₁g₂` by Lemma A (`gcd_mul_cross`). -/
def crossGcd (x y : ℕ × ℕ) : ℕ := Nat.gcd (x.1 * y.2) (y.1 * x.2)

/-- `D = m₁ − m₂ = (a₁b₂ − a₂b₁)/g`. -/
def crossDiff (x y : ℕ × ℕ) : ℕ := (x.1 * y.2) / crossGcd x y - (y.1 * x.2) / crossGcd x y





end Young.Hybrid


