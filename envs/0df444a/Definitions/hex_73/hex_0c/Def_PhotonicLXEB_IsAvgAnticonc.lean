-- Prove2me | Definitions.hex_73.hex_0c.Def_PhotonicLXEB_IsAvgAnticonc
-- name    : PhotonicLXEB_IsAvgAnticonc
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:13:52.568992+00:00
-- url     : https://prove2.me/theorems/730c5a93-6965-58e9-a6e4-82a7937a9b6f
-- title:
--   Definition 1: average-case anticoncentration of a sequence of states
-- statement:
--   A sequence of states $\rho_n\in D(\mathrm{Sym}^n(\mathbb C^{m_n}))$, $n\ge1$, **anticoncentrates on average** if there is a constant $C>0$, independent of $n$ and $m$, such that for every $\tau\in[0,1]$ and every $n\ge1$
--   $$\Pr_{U\sim\mathrm{Haar}(m_n),\ \mathbf n\sim\mathcal U_{m_n,n}}\Big[p_{\rho_n,U}(\mathbf n)\ge\frac{\tau}{|\mathcal S_{m_n,n}|}\Big]\ge\frac{(1-\tau)^2}C.$$
--
--   **Formalization Note** The paper states the definition for one state and remarks (footnote 5) that it is technically a property of a sequence of states with a sequence of mode numbers and one universal constant; the definition formalizes the sequence version. The value of the sequence at $n=0$ is ignored.
-- source:
--   arXiv:2604.15258v2, Definition 1, Eq. (62) and footnote 5, pp. 17-18

import Mathlib
import Definitions.hex_f3.hex_61.Def_PhotonicLXEB_lxeRef

namespace PhotonicLXEB

/-!
# Definition 1: average-case anticoncentration (of a sequence of states)

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Definition 1, Eq. (62) and
footnote 5, pp. 17–18.

"Let `ρ ∈ D(Sym^n(ℂ^m))`. We say that `ρ` exhibits anticoncentration if there exists a constant
`C > 0` (independent on `n` and `m`) such that, for every `τ ∈ [0, 1]` and every `n ≥ 1`,
`Pr_{U∼Haar(m), n∼U_{m,n}}(p_{ρ_n,U}(n) ≥ τ/|S_{m,n}|) ≥ (1 − τ)²/C`." Footnote 5: technically this
is a property of a sequence of states `ρ_n ∈ D(Sym^n(ℂ^{m_n}))` with a sequence of mode numbers
`(m_n)`, with one universal constant `C`. `IsAvgAnticonc mseq ρ` is that property for the sequence
`ρ n ∈ D(Sym^n(ℂ^{mseq n}))`, `n ≥ 1`.
-/

/-- Definition 1 (with footnote 5): the sequence of states `ρ n ∈ D(Sym^n(ℂ^{mseq n}))`, `n ≥ 1`,
anticoncentrates on average: one constant `C > 0` gives
`Pr_{U, n}[p_{ρ_n,U}(n) ≥ τ/|S_{m_n,n}|] ≥ (1 − τ)²/C` for all `τ ∈ [0, 1]` and all `n ≥ 1`. -/
def IsAvgAnticonc (mseq : ℕ → ℕ) (ρ : ∀ n : ℕ, Op (mseq n) n) : Prop :=
  (∀ n : ℕ, 1 ≤ n → IsSymState (ρ n)) ∧
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ∀ τ : ℝ, τ ∈ Set.Icc (0 : ℝ) 1 →
    (1 - τ) ^ 2 / C ≤
      prJoint (mseq n) n
        {p | τ / ((occPatterns (mseq n) n).card : ℝ) ≤ outProb (ρ n) (p.1 : Matrix _ _ ℂ) p.2}

end PhotonicLXEB


