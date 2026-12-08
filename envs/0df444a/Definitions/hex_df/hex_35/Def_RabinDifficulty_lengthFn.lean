-- Prove2me | Definitions.hex_df.hex_35.Def_RabinDifficulty_lengthFn
-- name    : RabinDifficulty_lengthFn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:10.503087+00:00
-- url     : https://prove2.me/theorems/df35cefe-c525-5608-9294-48bde3f91b6b
-- title:
--   The length of computation function $F_L(n)$ (Definition 3)
-- statement:
--   **Definition 3.** Let $(L,\omega)$ compute $f$ and let $m$ be a measure on proofs. The length of computation function is $F_L(n)=\min_{P\in C}m(L,P)$, $C=\{P\mid P\text{ proof of }\omega\bar n=\overline{f(n)}\text{ in }L\}$.
--
--   **Formalization Note** `lengthFn m L ω f n` is the `sInf` in $\mathbb N$ of $\{m(L,P)\mid P \text{ a proof of } \omega\bar n=\overline{f(n)}\}$. If $(L,\omega)$ computes $f$ the set is nonempty and this is the attained minimum. The printed $\bar m$ in $C$ is the numeral of $f(n)$, not the measure.
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 3, p. 7 (PDF 10)

import Mathlib
import Definitions.hex_55.hex_75.Def_RabinDifficulty_ProofMeasure
import Definitions.hex_f3.hex_86.Def_RabinDifficulty_Computes

/-!
# The length of computation function `F_L` (Definition 3)

Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 3, p. 7 (PDF 10):

"Let (L,ω) compute f and let m be a measure on proofs. The length of computation function
F_L(n) is defined by F_L(n) = min_{P∈C} m(L,P), C = {P | P proof of ω n̄ = m̄ in L}."

The `m̄` of `C` is the numeral of the value `f(n)` (the letter is reused; it is not the measure).
`lengthFn m L ω f n` is the infimum (`sInf` in `ℕ`) of `m(L,P)` over the proofs `P` of
`ω n̄ = (f n)‾` in `L`. When `(L, ω)` computes `f` the formula is a theorem, the set is
nonempty and the infimum is the attained minimum of the definition; the definition is only
applied to computing pairs (as in the report; off them `sInf ∅ = 0` is never used).
-/

namespace RabinDifficulty

open PostSystem

/-- Definition 3: `F_L(n)`, the least measure of a proof of `ω n̄ = (f n)‾` in `L`. -/
noncomputable def lengthFn (m : ProofMeasure) (L : PostSystem) (ω : Word) (f : ℕ → ℕ)
    (n : ℕ) : ℕ :=
  sInf {k | ∃ P, L.ProofOf P (formula ω n (f n)) ∧ m L P = k}

end RabinDifficulty


