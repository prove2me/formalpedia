-- Prove2me | Definitions.hex_db.hex_7b.Def_ZhangTheorem2Interface
-- name    : ZhangTheorem2Interface
-- status  : Definition
-- author  : @loader3229
-- created : 2026-12-14T13:41:30.617762+00:00
-- url     : https://prove2.me/theorems/db7bca07-9851-586b-80a5-920c7431a16f
-- title:
--   Zhang Theorem 2 interface (deviation, Type scale predicates)
-- statement:
--   Interface objects for Zhang (2014), Theorem 2: the general deviation $\Delta(\gamma;d,c)$ (§2), the deviation sum over $d\mid P(x), d<D_2$, the scale parameters $x_1=x^{3/8+8\varpi}$, $x_2=x^{1/2-4\varpi}$, and the Type I/II and Type III scale predicates (§2 (A1)--(A5)). These definitions contain no mathematical claims.
--
--   Matches Zhang (2014), §2 and (2.7).
-- source:
--   Zhang, Bounded gaps between primes, Ann. of Math. 179 (2014)

import Mathlib
import Definitions.hex_06.hex_0b.Def_BoundedPrimeGap_definitions_v2
import Definitions.hex_58.hex_4b.Def_ZhangSieve
import Definitions.hex_63.hex_eb.Def_ZhangMainTerms

namespace BoundedPrimeGap

/-!
  Interface objects for the proof of Zhang (2014), Theorem 2 (§6–§14).
  This file only fixes notation and contains no theorem, no lemma, no axiom.

  `zhangDelta` is the paper's Δ(γ; d, c) at (2.4); `zhangDeltaSum` is the
  deviation sum over d | P(x), d < D_2 = x^{1/2+2ϖ}, c ∈ C_i(d).  For
  γ = θ (the von Mangoldt/theta weight) `zhangDeltaSum` is exactly the
  paper's error (2.7), which `zhangError` formalises.
-/

/-- Zhang (2.4): Δ(γ; d, c) = Σ_{n∼x, n≡c (d)} γ(n) − (1/φ(d)) Σ_{n∼x,(n,d)=1} γ(n). -/
noncomputable def zhangDelta (x d c : ℕ) (γ : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico x (2 * x), if n % d = c % d then γ n else 0) -
    (1 / (Nat.totient d : ℝ)) *
      (∑ n ∈ Finset.Ico x (2 * x), if n.Coprime d then γ n else 0)

/-- Zhang (2.7) / (6.2): the deviation sum over d | P(x), d < D_2, c ∈ C_i(d).
    With γ = θ this is the error bounded by Theorem 2. -/
noncomputable def zhangDeltaSum {k : ℕ} (x : ℕ) (h : Fin k → ℕ) (γ : ℕ → ℝ) : ℝ :=
  ∑ i : Fin k,
    ∑ d ∈ (Nat.divisors (zhangP x)).filter
        (fun d : ℕ => (d : ℝ) < (zhangD x) ^ (2 : ℕ)),
      ∑ c ∈ zhangCi d h i, |zhangDelta x d c γ|

/-- Paper (2.13): x_1 = x^{3/8+8ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX1 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((3 : ℝ) / 8 + 8 * ((1 : ℝ) / 1168))

/-- Paper (2.13): x_2 = x^{1/2−4ϖ}, with ϖ = 1/1168. -/
noncomputable def zhangX2 (x : ℕ) : ℝ :=
  (x : ℝ) ^ ((1 : ℝ) / 2 - 4 * ((1 : ℝ) / 1168))

/-- Zhang §2, (A1)–(A3).  Type I: x_1 < N ≤ x_2; Type II: x_2 < N < 2 x^{1/2}.
    Peeled to the scale condition: γ is a Type I/II convolution if it is
    supported on a dyadic block determined by such an N. -/
def IsTypeI_II_Scale (x : ℕ) (_γ : ℕ → ℝ) : Prop :=
  ∃ N : ℕ,
    (zhangX1 x < (N : ℝ) ∧ (N : ℝ) ≤ zhangX2 x) ∨
    (zhangX2 x < (N : ℝ) ∧ (N : ℝ) < 2 * (x : ℝ) ^ ((1 : ℝ) / 2))

/-- Zhang §2, (A4)–(A5).  Type III: γ = α ∗ κ_{N_1} ∗ κ_{N_2} ∗ κ_{N_3} with
    N_3 ≤ N_2 ≤ N_1 and M N_1 ≤ x_1.  Peeled to the scale condition. -/
def IsTypeIII_Scale (x : ℕ) (_γ : ℕ → ℝ) : Prop :=
  ∃ M N1 N2 N3 : ℕ,
    N3 ≤ N2 ∧ N2 ≤ N1 ∧ (M : ℝ) * (N1 : ℝ) ≤ zhangX1 x

end BoundedPrimeGap


