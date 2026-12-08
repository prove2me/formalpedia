-- Prove2me | Definitions.hex_7e.hex_ae.Def_PrivAmpRenyi_TwoUniversal
-- name    : PrivAmpRenyi_TwoUniversal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:04:07.063694+00:00
-- url     : https://prove2.me/theorems/7eaed01f-f0b3-542a-94d9-89cab314b8b6
-- title:
--   Definition 5 — 2-universal families of hash functions
-- statement:
--   **Definition 5 (2-universal family of hash functions).** A family of hash functions $\mathcal H\subseteq\mathcal A\to\mathcal C$ with distribution $p$ is **2-universal** if, for any $a,a'\in\mathcal A$ with $a\neq a'$,
--
--   $$
--   \Pr_{h\sim p}\big[h(a)=h(a')\big]=\frac1{|\mathcal C|}.
--   $$
--
--   **Formalization Note** The family is an arbitrary index set $\mathcal H$ with a probability mass function $p$ and an evaluation map $h\mapsto\mathrm{hash}_h:\mathcal A\to\mathcal C$; the paper's $\mathcal H\subseteq\mathcal A\to\mathcal C$ is the case of the inclusion map. The probability is the outer measure of $p$, a value in $[0,\infty]$. The equality is as printed.
-- source:
--   Dupuis, Privacy amplification and decoupling without smoothing, arXiv:2105.05342v2, Definition 5, p. 7

import Mathlib

open scoped ENNReal

namespace PrivAmpRenyi

/-!
# 2-universal families of hash functions (Definition 5)

Dupuis, arXiv:2105.05342v2, Definition 5, p. 7. A family of hash functions `𝓗 ⊆ 𝒜 → 𝒞` with
distribution `p` is **2-universal** if, for any `a, a' ∈ 𝒜` with `a ≠ a'`,
`Pr_{h∼p}[h(a) = h(a')] = 1/|𝒞|`.

**Formalization Note.** The family is an arbitrary type `𝓗` with `p : PMF 𝓗` and an evaluation
`hash : 𝓗 → 𝒜 → 𝒞` (the paper's `𝓗 ⊆ 𝒜 → 𝒞` is the case of an injective `hash`; repetitions in a
family are allowed). The probability is the outer measure of `p`, in `ℝ≥0∞`; equality is as printed.
-/

/-- **Definition 5** (p. 7). `Pr_{h∼p}[h(a) = h(a')] = 1/|𝒞|` for all `a ≠ a'`. -/
def IsTwoUniversal {A C H : Type*} [Fintype C] (p : PMF H) (hash : H → A → C) : Prop :=
  ∀ a a' : A, a ≠ a' →
    p.toOuterMeasure {h | hash h a = hash h a'} = ((Fintype.card C : ℝ≥0∞))⁻¹

end PrivAmpRenyi


