-- Prove2me | Definitions.hex_fa.hex_07.Def_StableFairRandom_Rationalization
-- name    : StableFairRandom_Rationalization
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:37:19.293911+00:00
-- url     : https://prove2.me/theorems/fa074f40-020b-5bf3-988f-4dd13b2316ed
-- title:
--   Weak orders on $2^E$ and their rationalizations
-- statement:
--   (Appendix C, p. 32; $q=1$, subsets identified with indicator vectors.) A **weak order** on $2^E$ is a complete transitive relation on $\{0,1\}^E$. A **rationalization** of a weak order $\succsim$ is a normalized valuation on that domain, real-valued exactly on $\{0,1\}^E$ ($-\infty$ elsewhere) with value $0$ at $\varnothing$, that induces $\succsim$: $s\succsim t\iff h(s)\ge h(t)$.
-- source:
--   Imamura and Kawase, Stable and Fair Random Allocations in a Two-Sided Discrete-Concave Market, arXiv:2606.18574v2, Appendix C, p. 32

import Mathlib
import Definitions.hex_01.hex_95.Def_StableFairRandom_Choice

/-!
# Rationalizations of a weak order on `2^E`

Imamura and Kawase, arXiv:2606.18574v2, Appendix C (p. 32).
-/

namespace StableFairRandom

/-- A **normalized valuation on `2^E`** (Appendix C, p. 32), with subsets identified with
indicator vectors (`q = 1`): real-valued exactly on `{0,1}^E` (value `−∞` elsewhere) and
`h(∅) = 0`. -/
def IsNormalizedOnSubsets {E : Type*} (h : (E → ℤ) → WithBot ℝ) : Prop :=
  (∀ s, h s ≠ ⊥ ↔ InBox 1 s) ∧ h 0 = 0

/-- `h` **rationalizes** the weak order `R` over `2^E` (p. 32): `h` is a normalized valuation
on `2^E` that induces `R`, i.e. `R s t ⟺ h(s) ≥ h(t)` for `s, t ∈ {0,1}^E`. -/
def IsRationalization {E : Type*} (R : (E → ℤ) → (E → ℤ) → Prop)
    (h : (E → ℤ) → WithBot ℝ) : Prop :=
  IsNormalizedOnSubsets h ∧ ∀ s t, InBox 1 s → InBox 1 t → (R s t ↔ h t ≤ h s)

/-- `R` is a **weak order** (complete preorder) on `{0,1}^E ≅ 2^E`. -/
def IsWeakOrderOnSubsets {E : Type*} (R : (E → ℤ) → (E → ℤ) → Prop) : Prop :=
  (∀ s t, InBox 1 s → InBox 1 t → R s t ∨ R t s) ∧
    ∀ s t u, InBox 1 s → InBox 1 t → InBox 1 u → R s t → R t u → R s u

end StableFairRandom


