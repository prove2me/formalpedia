-- Prove2me | Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
-- name    : WernerTwoCopy_PartialTrace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:53.642231+00:00
-- url     : https://prove2.me/theorems/6f417f6b-8537-50f9-a9c9-c5054a6a8683
-- title:
--   Partial traces $\mathrm{tr}_1$, $\mathrm{tr}_2$ on $M_{d_1d_2}(\mathbb C)$
-- statement:
--   Identify $\mathbb C^{d_1}\otimes\mathbb C^{d_2}$ with $\mathbb C^{d_1d_2}$ through the ordered basis $(e_a\otimes f_b)$, so a matrix $C\in M_{d_1d_2}(\mathbb C)$ has entries $C_{(a,b),(c,d)}$ with $a,c\in[d_1]$, $b,d\in[d_2]$. The **partial traces** are
--
--   $$
--   (\mathrm{tr}_1 C)_{bd}=\sum_{a=1}^{d_1}C_{(a,b),(a,d)}\in M_{d_2}(\mathbb C),\qquad (\mathrm{tr}_2 C)_{ac}=\sum_{b=1}^{d_2}C_{(a,b),(c,b)}\in M_{d_1}(\mathbb C).
--   $$
--
--   So $\mathrm{tr}_1$ traces out the first tensor factor and $\mathrm{tr}_2$ the second. Every statement of the mission is phrased through these two maps.
--
--   **Formalization Note** The two factors are arbitrary finite index types; the statements use `Fin d1` and `Fin d2` (indices $0,\dots,d-1$).
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Eqs. (11)–(14), p. 5

import Mathlib

open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-!
# Partial traces `tr₁`, `tr₂`

arXiv:2607.24309v1, Eqs. (11)–(14), p. 5. A matrix `C ∈ M_{d1 d2}(ℂ)` is indexed by pairs `(a, b)`
(ordered basis `e_a ⊗ f_b`, (11)). `tr₁` traces out the FIRST tensor factor and lands in `M_{d2}`,
`tr₂` traces out the SECOND and lands in `M_{d1}`. The index types are arbitrary finite types
(`Fin d1`, `Fin d2` in every statement of the mission).
-/

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `tr₁ C`: trace out the first tensor factor, `(tr₁ C)_{bd} = Σ_a C_{(a,b),(a,d)}` (Eq. (13)). -/
def tr1 (C : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  fun b d => ∑ a, C (a, b) (a, d)

/-- `tr₂ C`: trace out the second tensor factor, `(tr₂ C)_{ac} = Σ_b C_{(a,b),(c,b)}` (Eq. (14)). -/
def tr2 (C : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  fun a c => ∑ b, C (a, b) (c, b)

end WernerTwoCopy


