-- Prove2me | Definitions.hex_76.hex_67.Def_ColourCodeMWD_ThreeSAT
-- name    : ColourCodeMWD_ThreeSAT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:52:53.890837+00:00
-- url     : https://prove2.me/theorems/766785fa-7009-523e-8871-0bbb5d9f02a6
-- title:
--   3-SAT formulas, satisfiability, and the formula F′ of Lemma 5
-- statement:
--   A 3-SAT formula over variables $V$ is a conjunction (a list) of clauses, each a disjunction of exactly three literals, a literal being a variable or its negation (published `MIPRE.SAT.Lit`, `MIPRE.SAT.Clause3`); its number of clauses is the length of the list. It is satisfiable if some TRUE/FALSE assignment makes every clause true (p. 4).
--
--   For $F$ in variables $X_1,\dots,X_n$ (indexed from $0$) with clauses $C_1,\dots,C_m$, the formula $F'$ of the proof of Lemma 5 (p. 13) is over the variables $Y, X_1,\dots,X_n, Z_1,\dots,Z_m$: the clause $C_i = \ell_1\lor\ell_2\lor\ell_3$ becomes the two clauses $\ell_1\lor\ell_2\lor Z_i$ and $\ell_3\lor Y\lor\lnot Z_i$.
-- source:
--   Walters, Turner, Minimum Weight Decoding in the Colour Code is NP-hard, arXiv:2603.04234v1, Section IV B, p. 4; Appendix B, p. 13

import Mathlib
import Definitions.hex_fb.hex_7b.Def_MIPRE_Foundations_SAT_Cnf

set_option autoImplicit false

namespace ColourCodeMWD

open MIPRE.SAT

/-! # 3-SAT formulas and the formula `F′` of Lemma 5

Walters–Turner, arXiv:2603.04234v1, Section IV B (p. 4) and Appendix B (p. 13).
Literals and three-literal clauses are the published `MIPRE.SAT.Lit` and
`MIPRE.SAT.Clause3` (a variable with a sign; exactly three literals, repetitions allowed). -/

/-- A 3-SAT formula over the variables `V`: the conjunction of a list of clauses, each the
disjunction of exactly three literals (p. 4). Its number of clauses is its length. -/
abbrev ThreeSAT (V : Type) := List (Clause3 V)

/-- The assignment `w` makes the formula `F` true. -/
def ThreeSAT.Holds {V : Type} (F : ThreeSAT V) (w : V → Bool) : Prop :=
  ∀ c ∈ F, c.eval w = true

/-- `F` is satisfiable: some TRUE/FALSE assignment of its variables makes it true (p. 4). -/
def ThreeSAT.Satisfiable {V : Type} (F : ThreeSAT V) : Prop :=
  ∃ w : V → Bool, F.Holds w

/-- The variables `Y, X₁, …, Xₙ, Z₁, …, Zₘ` of `F′` (Lemma 5, p. 13), indices from `0`. -/
inductive PrimeVar (n m : ℕ) where
  | Y : PrimeVar n m
  | X : Fin n → PrimeVar n m
  | Z : Fin m → PrimeVar n m

/-- A literal of `F` read as a literal of `F′` (`Xᵢ ↦ X i`). -/
def liftLit {n m : ℕ} (l : Lit (Fin n)) : Lit (PrimeVar n m) := ⟨PrimeVar.X l.var, l.pos⟩

/-- The formula `F′` built in the proof of Lemma 5 (p. 13): the `i`-th clause
`Cᵢ = ℓ₁ ∨ ℓ₂ ∨ ℓ₃` of `F` becomes the two clauses `ℓ₁ ∨ ℓ₂ ∨ Zᵢ` and `ℓ₃ ∨ Y ∨ ¬Zᵢ`. -/
def lemma5Formula {n : ℕ} (F : ThreeSAT (Fin n)) : ThreeSAT (PrimeVar n F.length) :=
  (List.finRange F.length).flatMap (fun i =>
    [⟨liftLit (F.get i).l₁, liftLit (F.get i).l₂, ⟨PrimeVar.Z i, true⟩⟩,
     ⟨liftLit (F.get i).l₃, ⟨PrimeVar.Y, true⟩, ⟨PrimeVar.Z i, false⟩⟩])

end ColourCodeMWD


