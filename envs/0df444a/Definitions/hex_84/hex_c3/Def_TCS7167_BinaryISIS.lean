-- Prove2me | Definitions.hex_84.hex_c3.Def_TCS7167_BinaryISIS
-- name    : TCS7167_BinaryISIS
-- status  : Definition
-- author  : @Brian Carpenter
-- created : 2026-12-14T08:02:54.705703+00:00
-- url     : https://prove2.me/theorems/84c34dfd-2f36-56fa-a932-92c75eabc6f0
-- title:
--   Ajtai's binary knapsack $Ax \bmod q$ as a word function, and average-case binary ISIS
-- statement:
--   Ajtai's knapsack function $f_A(x) = Ax \bmod q$ on binary inputs, packaged as a total word function for the Atlas500 one-way-function game (TCS-7167). The definition also states the average-case binary ISIS assumption.
--
--   **Parameters at level $j$.** $n = 2^j$ rows, $q = 2^{4j} = n^4$, and $m = 8j\,2^j = 2n\log_2 q$ columns. Input length $N$ uses the largest level $j$ whose budget $m + nm\log_2 q$ fits within $N$.
--
--   **Candidate.** An input $w$ of length $N$ is read as the plant $x \in \{0,1\}^m$ (first $m$ bits), then the entries of $A \in \mathbb{Z}_q^{n\times m}$ in row-major order (little-endian, $\log_2 q$ bits each), then ignored padding. The output is $1^N0$ followed by one block per row $i$: the bits of row $A_i$, then the bits of $(Ax)_i \bmod q$. The unary tag forces every preimage to have length $N$.
--
--   **Assumption `ISISHard`.** For every uniform polynomial-time sampler $S$ (in the Atlas sense, with empty advice), the following success probability is negligible in $N$. $S$ is given the framed challenge `tuple [unary N, output N A t, []]` with $A$ and $t \in \mathbb{Z}_q^n$ uniform, and must return a word whose first $m$ bits $x'$ satisfy $Ax' \equiv t \pmod q$. This is average-case inhomogeneous SIS with $\{0,1\}$ solutions, as in Gentry–Peikert–Vaikuntanathan. It holds whenever the standard $\ell_2$ version with $\beta = \sqrt m$ holds, because binary solutions are a special case.
-- source:
--   M. Ajtai, Generating hard instances of lattice problems, STOC 1996, pp. 99-108 (ECCC TR96-007), the function A x mod q on 0/1 vectors; C. Gentry, C. Peikert, V. Vaikuntanathan, Trapdoors for hard lattices and new cryptographic constructions, STOC 2008, https://eprint.iacr.org/2007/432 (inhomogeneous SIS). Instantiated with n = 2^j, q = 2^(4j), m = 8j 2^j. Target: TCS-7167, https://vaclavrozhon.github.io/atlas/index.html#TCS-7167

import Definitions.hex_2a.hex_94.Def_TCS500_B_Foundations
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Find

/-! Ajtai's knapsack function `x ↦ A x mod q` on binary inputs, packed as a
word function for the Atlas500 one-way-function statement, together with the
average-case binary inhomogeneous SIS assumption with uniform targets.
Level `j` uses `n = 2^j` rows, modulus `q = 2^(4j) = n^4` and `m = 8 j 2^j = 2 n log₂ q`
columns. -/

namespace TCS7167BinaryISIS
open Atlas500.B

def rows (j : ℕ) := 2^j
def ebits (j : ℕ) := 4*j
def cols (j : ℕ) := 8*j*2^j
def budget (j : ℕ) := cols j + rows j * cols j * ebits j
def level (N : ℕ) := Nat.findGreatest (fun j => budget j ≤ N) N

private theorem fits (N : ℕ) : budget (level N) ≤ N :=
  Nat.findGreatest_spec (P := fun j => budget j ≤ N) (Nat.zero_le N) (by simp [budget, cols])

abbrev Residue (j : ℕ) := ZMod (2^(ebits j))
abbrev Matrix (j : ℕ) := Fin (rows j) → Fin (cols j) → Residue j
abbrev Syndrome (j : ℕ) := Fin (rows j) → Residue j
abbrev Plant (j : ℕ) := Cube (cols j)

/-- `A x mod q` for a binary vector `x`. -/
def syndrome {j : ℕ} (A : Matrix j) (x : Plant j) : Syndrome j :=
  fun i => ∑ l, if x l then A i l else 0

def split (p q : ℕ) : Cube (p+q) ≃ Cube p × Cube q :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Little-endian binary digits of a residue. -/
noncomputable def residueBits (j : ℕ) : Cube (ebits j) ≃ Residue j :=
  ((Equiv.piCongrRight fun _ => finTwoEquiv.symm).trans finFunctionFinEquiv).trans
    (ZMod.finEquiv _).toEquiv

/-- Consecutive blocks of `ebits j` bits, one block per entry. -/
noncomputable def blocks (j r : ℕ) : Cube (r * ebits j) ≃ (Fin r → Residue j) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => residueBits j)

/-- Entries in row-major order. -/
noncomputable def matrixBits (j : ℕ) : Cube (rows j * cols j * ebits j) ≃ Matrix j :=
  (blocks j (rows j * cols j)).trans
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _))

/-- An input of length `N` is the plant `x` (first `m` bits), then the matrix, then unused padding. -/
noncomputable def layout (N : ℕ) :
    Cube N ≃ (Plant (level N) × Matrix (level N)) × Cube (N - budget (level N)) :=
  let j := level N
  let castBits := Equiv.arrowCongr (finCongr (Nat.add_sub_of_le (fits N)).symm) (Equiv.refl Bool)
  castBits.trans ((split (budget j) (N - budget j)).trans
    (Equiv.prodCongr ((split (cols j) (rows j * cols j * ebits j)).trans
      (Equiv.prodCongr (Equiv.refl _) (matrixBits j))) (Equiv.refl _)))

/-- Unary length tag. It makes every preimage have the length of the original input. -/
def tag (N : ℕ) (payload : Word) : Word := List.replicate N true ++ false :: payload

/-- One block per row: the row's entries, then the row's syndrome entry. -/
noncomputable def rowBits (j : ℕ) :
    Cube (cols j * ebits j + ebits j) ≃ (Fin (cols j) → Residue j) × Residue j :=
  (split _ _).trans (Equiv.prodCongr (blocks j (cols j)) (residueBits j))

noncomputable def publicBits (j : ℕ) :
    Cube (rows j * (cols j * ebits j + ebits j)) ≃
      (Fin (rows j) → (Fin (cols j) → Residue j) × Residue j) :=
  ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.curry _ _ _)).trans (Equiv.piCongrRight fun _ => rowBits j)

/-- Tagged public data. Row `i` contributes its `m` entries followed by `t i`. -/
noncomputable def output (N : ℕ) (A : Matrix (level N)) (t : Syndrome (level N)) : Word :=
  tag N (List.ofFn ((publicBits (level N)).symm fun i => (A i, t i)))

/-- The candidate one-way function: publish the matrix and `A x mod q`. -/
noncomputable def candidate (w : Word) : Word :=
  let p := ((layout w.length) w.get).1
  output w.length p.2 (syndrome p.2 p.1)

/-- Read a claimed binary solution from the first `m` bits of a reply.
Missing bits count as false, so every reply has a defined meaning. -/
def guess (N : ℕ) (w : Word) : Plant (level N) := fun i => w[i.val]?.getD false

noncomputable def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ x, f x) / Fintype.card α

/-- Success probability of a solver for binary ISIS with a uniform matrix and
a uniform target. It sees the framed challenge and empty advice, exactly as
in the Atlas one-way-function game. -/
noncomputable def solve (S : Sampler Word Word) (N : ℕ) : ℝ :=
  avg fun A : Matrix (level N) => avg fun t : Syndrome (level N) =>
    mean S id (tuple [unary N, output N A t, []]) fun z => indicator (syndrome A (guess N z) = t)

/-- Average-case binary inhomogeneous SIS: no fast uniform sampler finds a
binary preimage of a uniform target with non-negligible probability. -/
def ISISHard : Prop :=
  ∀ S : Sampler Word Word, fastSampler id id S → negligible (solve S)

end TCS7167BinaryISIS


