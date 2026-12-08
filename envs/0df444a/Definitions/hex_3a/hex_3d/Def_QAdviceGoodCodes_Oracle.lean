-- Prove2me | Definitions.hex_3a.hex_3d.Def_QAdviceGoodCodes_Oracle
-- name    : QAdviceGoodCodes_Oracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:01:11.037668+00:00
-- url     : https://prove2.me/theorems/3a3d70a3-0100-5bdd-9c78-0232abead10a
-- title:
--   Hash functions under $\mathrm{Bias}_{q,1/\lambda^4,\mathbb F_q^\lambda}$, the oracle $O[H,E]$, valid tuples and query-free guessers
-- statement:
--   For a prime $q$ and $\lambda$ ($\Sigma=\mathbb F_q^\lambda$, $C=\mathrm{Mult}_{\lambda,\mathbb F_q,\lambda^3}$; specialized to $q=q(\lambda)$, the code family $C_\lambda$):
--
--   - hash functions $H:[q]\times\Sigma\to\{0,1\}$ (curried) and $\Pr_{H\leftarrow\mathrm{Bias}_{q,1/\lambda^4,\Sigma}}$, $\mathbb E_H$;
--   - the padded target $x\|0^{q-\lambda}$ of $x\in\{0,1\}^\lambda$;
--   - the oracle $O[H,E](x,v)=1$ iff $(x\|0^{q-\lambda},v)\in R_{C,H}$ and $(x,v)\in E$, for $E\subseteq\{0,1\}^\lambda\times\Sigma^q$;
--   - a tuple $((x_i,v_i))_{i\le\ell}$ is valid if the pairs are pairwise distinct and $(x_i\|0^{q-\lambda},v_i)\in R_{C,H}$;
--   - (sub-)probability distributions on finite sets; the success probability of a query-free guesser, given by a distribution on $\ell$-tuples that does not depend on $H$.
-- source:
--   arXiv:2602.09385v2, Section 6 preamble, p. 20; Lemmas 6.4 and 6.6, pp. 21-22

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false

/-!
The objects of Sections 6–7 that involve no algorithm (arXiv:2602.09385v2, pp. 20–24): the hash
functions `H : [q] × F_q^λ → {0,1}` sampled from `Bias_{q,1/λ^4,F_q^λ}`, the padded target
`x ‖ 0^{q−λ}`, the oracle `O[H, E]` on `{0,1}^λ × Σ^q`, lists of `ℓ` pairwise distinct points of
`R_{C_λ,H}`, and query-free guessers (probability distributions on `ℓ`-tuples that do not depend
on `H`).

Each object is given for an arbitrary prime `q` (suffix `Q`) and specialized to the code family
`C_λ = Mult_{λ, F_{q(λ)}, λ³}` of Section 6 with `q(λ)` the smallest prime above `λ^5`
(footnote 7, p. 20).
-/

namespace QAdviceGoodCodes

/-- Functions `H : [q] × F_q^λ → {0,1}`, written curried (`H i = H(i, ·)`). -/
abbrev HashQ (q lam : ℕ) : Type := Fin q → (Fin lam → ZMod q) → Bool

/-- Hash functions for the code family `C_λ` (`q = q(λ)`). -/
abbrev Hash (lam : ℕ) : Type := HashQ (qOf lam) lam

/-- The input domain `{0,1}^λ × Σ^q`, `Σ = F_q^λ`, of the oracle `O[H, E]`. -/
abbrev XQ (q lam : ℕ) : Type := (Fin lam → Bool) × Word (Fin q) lam (ZMod q)

/-- `{0,1}^λ × Σ^q` for `q = q(λ)`. -/
abbrev Xc (lam : ℕ) : Type := XQ (qOf lam) lam

/-- The padded target `x ‖ 0^{q−λ} ∈ {0,1}^q` of `x ∈ {0,1}^λ`. -/
def pad {lam q : ℕ} (x : Fin lam → Bool) : Fin q → Bool :=
  fun i => if h : (i : ℕ) < lam then x ⟨i, h⟩ else false

/-- `Pr_{H ← Bias_{q,1/λ^4,F_q^λ}}[P(H)]`: every value `H(i, σ)` is independently `1` with
probability `1/λ^4` (Definition 5.12 with `p = 1/λ^4`; Section 6, p. 20). -/
noncomputable def hashPr (q lam : ℕ) [Fact q.Prime] (P : HashQ q lam → Prop) : ℝ :=
  biasPr ((1 : ℝ) / (lam : ℝ) ^ 4) P

/-- `E_{H ← Bias_{q,1/λ^4,F_q^λ}}[g(H)]`. -/
noncomputable def hashExp (q lam : ℕ) [Fact q.Prime] (g : HashQ q lam → ℝ) : ℝ :=
  biasExp ((1 : ℝ) / (lam : ℝ) ^ 4) g

open Classical in
/-- The oracle `O[H, E](x, v) = 1` iff `(x ‖ 0^{q−λ}, v) ∈ R_{C,H}` and `(x, v) ∈ E`
(Section 6, p. 20), for `C = Mult_{λ,F_q,λ³}`. -/
noncomputable def cissOracleQ (q lam : ℕ) [Fact q.Prime] (H : HashQ q lam) (E : Set (XQ q lam)) :
    XQ q lam → Bool :=
  fun xv => decide ((pad xv.1, xv.2) ∈ codeRel (multCodeQ q lam) H ∧ xv ∈ E)

/-- `O[H, E]` for the code family `C_λ`. -/
noncomputable abbrev cissOracle (lam : ℕ) (H : Hash lam) (E : Set (Xc lam)) : Xc lam → Bool :=
  cissOracleQ (qOf lam) lam H E

/-- A tuple `((x_1, v_1), …, (x_ℓ, v_ℓ))` is a list of `ℓ` distinct points of `R_{C,H}`:
`(x_i, v_i) ≠ (x_j, v_j)` for `i ≠ j` and `(x_i ‖ 0^{q−λ}, v_i) ∈ R_{C,H}` for every `i`
(Lemmas 6.4 and 6.6, pp. 21–22), for `C = Mult_{λ,F_q,λ³}`. -/
def ValidTupleQ (q lam : ℕ) [Fact q.Prime] {ℓ : ℕ} (H : HashQ q lam) (T : Fin ℓ → XQ q lam) : Prop :=
  Function.Injective T ∧ ∀ i, (pad (T i).1, (T i).2) ∈ codeRel (multCodeQ q lam) H

/-- A sub-probability distribution on a finite set (missing mass is a failure output). -/
def IsSubDist {α : Type} [Fintype α] (D : α → ℝ) : Prop := (∀ a, 0 ≤ D a) ∧ ∑ a, D a ≤ 1

/-- A probability distribution on a finite set. -/
def IsDist {α : Type} [Fintype α] (D : α → ℝ) : Prop := (∀ a, 0 ≤ D a) ∧ ∑ a, D a = 1

open Classical in
/-- The success probability `Pr[{(x_i, v_i)} ← Guesser(1^ℓ) is a list of ℓ distinct points of
R_{C,H}]` of a query-free guesser, given by its output distribution `D` on `ℓ`-tuples (which does
not depend on `H`: the guesser makes no queries). -/
noncomputable def guessSuccQ (q lam : ℕ) [Fact q.Prime] {ℓ : ℕ} (D : (Fin ℓ → XQ q lam) → ℝ)
    (H : HashQ q lam) : ℝ :=
  ∑ T, if ValidTupleQ q lam H T then D T else 0

end QAdviceGoodCodes


