-- Prove2me | Definitions.hex_57.hex_2d.Def_ProperEqExtensive_Cx
-- name    : ProperEqExtensive_Cx
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:50.355895+00:00
-- url     : https://prove2.me/theorems/572d2803-fe75-5ea4-93cd-8a8808413c4c
-- title:
--   Binary encodings; NP-, coNP-, #P-hardness; Turing reductions; total search problems and their reductions
-- statement:
--   All inputs and outputs are binary strings. Naturals are written in self-delimiting binary, integers as sign and magnitude, rationals as numerator and denominator in lowest terms, lists element by element with a continuation bit. Polynomial-time computability, P, NP and coNP are the published `CookPvsNP` definitions (one-tape Turing machines, polynomial-time many-one reductions). A promise problem $(Y,N)$ is NP-hard (coNP-hard) if every NP (coNP) language over a finite nonempty alphabet maps by a polynomial-time function members into $Y$ and non-members into $N$; a language is NP-hard if every NP language polynomial-time reduces to it. $\#P$ is the class of functions counting witnesses $y\in\{0,1\}^{|w|^k+k}$ of a polynomial-time checking relation. A function $f$ is polynomial-time Turing reducible to an oracle $O$ if a polynomial-time controller, reading the input and the oracle answers so far, makes polynomially many adaptive queries, keeps a polynomial-length transcript and halts with output $f(x)$. A promise function problem is #P-hard under Turing reductions if every oracle correct on all promise instances Turing-computes every #P function (output in binary). A search problem $R:\Sigma^*\to2^{\Sigma^*}$ is total if every $R(x)$ is nonempty, and $R$ reduces to $R'$ (§2.2.1) if polynomial-time $P,P'$ satisfy $P'(x,y)\in R(x)$ for every $y\in R'(P(x))$; no verification of solutions is required (Remark 2.9).
--
--   **Formalization Note** The paper writes the reduction as $P'(R'(P(x)))\subseteq R(x)$ "following Etessami and Yannakakis [2007]"; in that reference $P'$ also reads $x$, which is the reading used.
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, §2.2.1, p. 6 (PDF 8); Remark 2.9, pp. 6-7 (PDF 8-9)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs

noncomputable section

namespace ProperEqExtensive

open Classical

/-! ### Finite-string encodings (all inputs and outputs are binary strings, §2.2.1) -/

/-- Self-delimiting binary code of a natural number: each bit `b` of `n` (least significant
first) is written `true b`, and the code ends with `false`. -/
def encNat (n : ℕ) : List Bool := (Nat.bits n).flatMap (fun b => [true, b]) ++ [false]

/-- Code of an integer: its sign bit, then its absolute value. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- Code of a rational number in lowest terms: numerator, then denominator, both in binary. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- Self-delimiting code of a list: each element's (self-delimiting) code is preceded by `true`,
and the list ends with `false`. -/
def encList {α : Type} (e : α → List Bool) (l : List α) : List Bool :=
  l.flatMap (fun a => true :: e a) ++ [false]

/-- Self-delimiting code of a bit string. -/
def encBits (l : List Bool) : List Bool := encList (fun b => [b]) l

/-- Code of an optional natural number. -/
def encOptNat : Option ℕ → List Bool
  | none => [false]
  | some n => true :: encNat n

/-- Code of a rational vector `x ∈ ℚ^n` (its coordinates in order). -/
def encRatVec {n : ℕ} (x : Fin n → ℚ) : List Bool := encList encRat (List.ofFn x)

/-- The real vector of a rational vector. -/
def ratVec {n : ℕ} (u : Fin n → ℚ) : Fin n → ℝ := fun k => (u k : ℝ)

/-! ### Decision problems: NP- and coNP-hardness (machine model: the published `CookPvsNP`
definitions, one-tape Turing machines, polynomial-time many-one reductions) -/

/-- A promise problem `(Y, N)` over binary strings is hard for the class `C` under
polynomial-time many-one reductions: for every finite nonempty alphabet and every language
`L ∈ C`, a polynomial-time computable `f` maps members of `L` into `Y` and non-members into `N`. -/
def PromiseHardFor (C : ∀ (Sym : Type) [Fintype Sym], Set (CookPvsNP.Lang Sym))
    (Y N : Set (List Bool)) : Prop :=
  ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym] (L : CookPvsNP.Lang Sym), L ∈ C Sym →
    ∃ f : List Sym → List Bool, CookPvsNP.PolyTimeComputable f ∧
      ∀ x, (x ∈ L → f x ∈ Y) ∧ (x ∉ L → f x ∈ N)

/-- NP-hardness of the promise problem "decide whether the input is in `Y` or in `N`". -/
def PromiseNPHard (Y N : Set (List Bool)) : Prop := PromiseHardFor CookPvsNP.NP Y N

/-- coNP-hardness of the promise problem "decide whether the input is in `Y` or in `N`". -/
def PromiseCoNPHard (Y N : Set (List Bool)) : Prop := PromiseHardFor CookPvsNP.coNP Y N

/-- NP-hardness of a language over binary strings under polynomial-time many-one reductions. -/
def LangNPHard (L : CookPvsNP.Lang Bool) : Prop :=
  ∀ (Sym : Type) [Fintype Sym] [Nonempty Sym] (L' : CookPvsNP.Lang Sym),
    L' ∈ CookPvsNP.NP Sym → CookPvsNP.PolyReducible L' L

/-! ### Counting: #P and #P-hardness under polynomial-time Turing reductions -/

/-- The class `#P` of counting functions on binary strings: `f w` is the number of witnesses
`y ∈ {0,1}^{|w|^k + k}` of a polynomial-time checking relation `R`. -/
def SharpP : Set (List Bool → ℕ) :=
  { f | ∃ (R : List Bool → List Bool → Prop) (k : ℕ),
      CookPvsNP.checkLang R ∈ CookPvsNP.P (Option (Bool ⊕ Bool)) ∧
      ∀ w, f w = Fintype.card { y : Fin (w.length ^ k + k) → Bool // R w (List.ofFn y) } }

/-- The transcript of an oracle computation: the input followed by the oracle answers so far. -/
def transcript (x : List Bool) (as : List (List Bool)) : List Bool := encList encBits (x :: as)

/-- Oracle answers after `r` rounds of the controller `M` with oracle `O` on input `x`: in each
round `M` reads the transcript and either asks the query `q` (output `true :: q`) or halts. -/
def oracleAnswers (M O : List Bool → List Bool) (x : List Bool) : ℕ → List (List Bool)
  | 0 => []
  | r + 1 =>
      match M (transcript x (oracleAnswers M O x r)) with
      | true :: q => oracleAnswers M O x r ++ [O q]
      | _ => oracleAnswers M O x r

/-- Polynomial-time Turing reduction of the function `f` to the oracle `O`: a polynomial-time
controller `M` asks at most polynomially many adaptive queries, its transcript stays of polynomial
length (so the total running time is polynomial), and it halts with output `f x`
(`M` outputs `false :: f x`). -/
def PolyTuringReducible (f O : List Bool → List Bool) : Prop :=
  ∃ M : List Bool → List Bool, CookPvsNP.PolyTimeComputable M ∧ ∃ k : ℕ, ∀ x, ∃ r ≤ x.length ^ k + k,
    (∀ r' < r, (M (transcript x (oracleAnswers M O x r'))).head? = some true) ∧
    M (transcript x (oracleAnswers M O x r)) = false :: f x ∧
    ∀ r' ≤ r, (transcript x (oracleAnswers M O x r')).length ≤ x.length ^ k + k

/-- A promise function problem (instances satisfying `Valid`, correct outputs `Correct x y`) is
`#P`-hard under polynomial-time Turing reductions: every oracle that answers correctly on every
valid instance computes, with polynomial-time Turing reductions, every `#P` function (output in
binary). The oracle is arbitrary off the promise. -/
def SharpPHardTuring (Valid : List Bool → Prop) (Correct : List Bool → List Bool → Prop) : Prop :=
  ∀ O : List Bool → List Bool, (∀ x, Valid x → Correct x (O x)) →
    ∀ f ∈ SharpP, PolyTuringReducible (fun w => encNat (f w)) O

/-! ### Total search problems and polynomial-time reductions (§2.2.1) -/

/-- A search problem `R : Σ* → 2^{Σ*}` over the binary alphabet. -/
abbrev SearchProblem : Type := List Bool → Set (List Bool)

/-- A search problem is total if every input has a solution. -/
def SearchProblem.Total (R : SearchProblem) : Prop := ∀ x, (R x).Nonempty

/-- The pair `(x, y)` written over the alphabet `Option (Bool ⊕ Bool)` (`none` separates). -/
def pairCode (x y : List Bool) : List (Option (Bool ⊕ Bool)) :=
  x.map (some ∘ Sum.inl) ++ none :: y.map (some ∘ Sum.inr)

/-- §2.2.1: `R` polynomial-time reduces to `R'`: polynomial-time computable `P`, `P'` such that
`P'` maps every solution `y` of `P(x)` (together with `x`) to a solution of `x`. No efficient
verification of solutions is required (Remark 2.9). -/
def SearchReduces (R R' : SearchProblem) : Prop :=
  ∃ (P : List Bool → List Bool) (P' : List (Option (Bool ⊕ Bool)) → List Bool),
    CookPvsNP.PolyTimeComputable P ∧ CookPvsNP.PolyTimeComputable P' ∧
      ∀ x y, y ∈ R' (P x) → P' (pairCode x y) ∈ R x

end ProperEqExtensive


