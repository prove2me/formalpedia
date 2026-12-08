-- Prove2me | Definitions.hex_67.hex_b1.Def_RabinDifficulty_Harder
-- name    : RabinDifficulty_Harder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:45:52.860524+00:00
-- url     : https://prove2.me/theorems/67b1543e-bd7f-5373-b7ea-a78adb87bc16
-- title:
--   The relations $g\prec f$ (functions) and $S\prec R$ (recursive sets) (Definition 4, twice)
-- statement:
--   **Definition 4 (functions).** A computable function $f$ is more difficult to compute than a computable function $g$, $g\prec f$, if there is a system $M$ computing $g$ such that for every $L$ computing $f$ there is an integer $n_0$ with $n_0<n\Rightarrow F_M(n)<F_L(n)$.
--
--   **Definition 4 (sets).** A recursive set $R$ has a more difficult decision problem than a recursive set $S$, $S\prec R$, if $f_S\prec f_R$ for the characteristic functions.
--
--   **Formalization Note** Both relations take the measure on proofs $m$ as an explicit argument. "A system $M$ computing $g$" and "every $L$ computing $f$" are pairs $(M,\omega')$, $(L,\omega)$. `Harder m g f` contains the conjunct `PostComputable f` (the definition is made for computable $f$); $g$ is computable since $M$ computes it. `HarderSet m S R := Harder m (charFn S) (charFn R)`, so $S$ and $R$ are recursive.
-- source:
--   Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 4 (functions, Section 2), pp. 8-9 (PDF 11-12); Definition 4 (sets, Section 3), p. 14 (PDF 17)

import Mathlib
import Definitions.hex_df.hex_35.Def_RabinDifficulty_lengthFn

/-!
# The relation `g ≺ f` for functions and `S ≺ R` for recursive sets (Definition 4, twice)

Rabin, Hebrew Univ. Tech. Rep. No. 2 (1960), Definition 4 (functions, Section 2), pp. 8-9
(PDF 11-12):

"A computable function f is said to be more difficult to compute than a computable function g
(in symbols: g ≺ f) if there exists a system M computing g such that for every L computing f
there exists an integer n_0 for which (1) n_0 < n ⟶ F_M(n) < F_L(n)."

Definition 4 (sets, Section 3), p. 14 (PDF 17): "A recursive set R will be said to posses a more
difficult decision problem than a recursive set S, in symbols: S ≺ R, if for the respective
characteristic functions f_R and f_S, f_S ≺ f_R holds."

Conventions. The relation depends on the measure on proofs `m` (fixed but arbitrary in the
report), which is an explicit argument. "A system M computing g" and "every L computing f" are
pairs `(M, ω')`, `(L, ω)` (Definition 2). The definition is made for a computable `f`: that is
the conjunct `PostComputable f` (`g` is computable because `M` computes it). For sets, both
`S` and `R` are then recursive.
-/

namespace RabinDifficulty

/-- Definition 4 (functions): `g ≺ f` for the measure `m`. -/
def Harder (m : ProofMeasure) (g f : ℕ → ℕ) : Prop :=
  PostComputable f ∧
    ∃ (M : PostSystem) (ω' : Word), Computes M ω' g ∧
      ∀ (L : PostSystem) (ω : Word), Computes L ω f →
        ∃ n₀ : ℕ, ∀ n, n₀ < n → lengthFn m M ω' g n < lengthFn m L ω f n

/-- Definition 4 (sets): `S ≺ R` for the measure `m`: `f_S ≺ f_R` for the characteristic
functions. -/
def HarderSet (m : ProofMeasure) (S R : Set ℕ) : Prop := Harder m (charFn S) (charFn R)

end RabinDifficulty


