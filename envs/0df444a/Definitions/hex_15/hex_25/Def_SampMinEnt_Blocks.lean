-- Prove2me | Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
-- name    : SampMinEnt_Blocks
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:12:01.691506+00:00
-- url     : https://prove2.me/theorems/1525110c-8020-5390-b862-23e19f230efa
-- title:
--   Blocks $X^n$, marginals $\rho_{X_AE}$, $\rho_{X_AX_BE}$, $\rho_E$, $X_{>j}$, $H(X_A|E)_{\rho/\sigma}$, $H(X_j|X_BE)_\rho$, and the sampled state $\rho_{X_SSE}$
-- statement:
--   $X^n=(X_1,\dots,X_n)$ on a finite alphabet $\mathcal X$, indexed by `Fin n → X` (coordinate $i$ is the paper's $X_{i+1}$); $\rho_{X^nE}$ is an operator on $\mathcal X^n\otimes E$.
--
--   - For $A\subseteq[n]$, $X_A$ is indexed by `{i // i ∈ A} → X`; $\rho_{X_AE}$ traces out the other coordinates; $\rho_{X_AX_BE}$ (disjoint $A,B$) is an operator on $X_A\otimes(X_B\otimes E)$; $\rho_E$.
--   - $X_{>j}=X_{j+1}\cdots X_n$ for a level $j\in\{0,\dots,n\}$ (`above n j`, the coordinates $i\ge j$ in 0-based indexing); $X_{>0}=X^n$, $X_{>n}=\emptyset$; $X_{>j\cap S}=X_{>j}\cap S$.
--   - $H(X_A|E)_{\rho/\sigma}$, $H(\emptyset|E)_{\rho/\sigma}$ (on $\rho_E$), and $H(X_j|X_BE)_\rho$ for a coordinate $j$ (with $B=X_{>j}$ or $X_{>j\cap S}$).
--   - For a subset $s$ of size $r$, $X_s\in\mathcal X^r$ is the concatenation of the blocks $X_i$, $i\in s$, in increasing order; $\rho_{X_SSE}=\sum_sP_S(s)|s\rangle\langle s|\otimes\rho_{X_sE}$ for $S$ independent of $X^nE$ (Theorem 6.18), an operator on $X_S\otimes(S\otimes E)$.
--
--   **Formalization Note** For $A=\emptyset$, $H(X_\emptyset|E)$ is the entropy with a one-point system $X_\emptyset$, which equals $H(\emptyset|E)$ (p. 17: "equal to $H(A|B)_{\rho/\sigma}$ if $H_A$ is trivial"). In `sampledState` the blocks of subsets of the wrong size are $0$; they carry $P_S$-weight $0$.
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Section 3.1, p. 8; Section 4, p. 11; Lemma 6.11, p. 35; Theorem 6.18, p. 39

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Section 3.1, p. 8 and Section 4, p. 11: "we consider an n-tuple
X^n = (X_1, …, X_n) of random variables on X^n, where X is a (large) alphabet"; "X_{>j} =
X_{j+1} … X_n", "X_{≤j} = X_1 … X_j"; Lemma 6.11, p. 35: "X_{>j∩S} denotes (X_i)_{i∈S, i>j} (this
is equal to ∅ if j > n)"; Section 2.4, p. 6: the condenser outputs X_S, "the concatenation of the
corresponding blocks"; Theorem 6.18, p. 39: S "independent of X^nE", so that
ρ_{X_S S E} = Σ_s P_S(s) |s⟩⟨s| ⊗ ρ_{X_s E}.

The system `X^n` is indexed by `Fin n → X` (coordinate `i : Fin n` is the paper's `X_{i+1}`), and
an operator `ρ_{X^nE}` is a matrix on `(Fin n → X) × E`. For `A ⊆ [n]` the system `X_A` is indexed
by `{i // i ∈ A} → X`; marginals trace out every other coordinate.
-/

namespace SampMinEnt

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {n : ℕ}

/-- Glue values on `A` and on its complement into a full string `x ∈ X^n`. -/
def glue (A : Finset (Fin n)) (x : {i // i ∈ A} → X) (z : {i // i ∉ A} → X) : Fin n → X :=
  fun i => if h : i ∈ A then x ⟨i, h⟩ else z ⟨i, h⟩

/-- Glue values on `A`, on `B` and on the rest into a full string (`A` takes precedence; used
for disjoint `A`, `B`). -/
def glue2 (A B : Finset (Fin n)) (x : {i // i ∈ A} → X) (y : {i // i ∈ B} → X)
    (z : {i // i ∉ A ∧ i ∉ B} → X) : Fin n → X :=
  fun i => if h : i ∈ A then x ⟨i, h⟩ else if h' : i ∈ B then y ⟨i, h'⟩ else z ⟨i, ⟨h, h'⟩⟩

/-- The marginal `ρ_{X_A E}` of `ρ_{X^nE}`: trace out the coordinates outside `A`. -/
def margXE (A : Finset (Fin n)) (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ) :
    Matrix (({i // i ∈ A} → X) × E) (({i // i ∈ A} → X) × E) ℂ :=
  Matrix.of fun p q => ∑ z : {i // i ∉ A} → X, ρ (glue A p.1 z, p.2) (glue A q.1 z, q.2)

/-- The marginal `ρ_{X_A X_B E}` of `ρ_{X^nE}` for disjoint `A, B ⊆ [n]`, as an operator on
`X_A ⊗ (X_B ⊗ E)` (so that `H(X_A|X_B E)` conditions on the second factor). -/
def margXXE (A B : Finset (Fin n)) (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ) :
    Matrix (({i // i ∈ A} → X) × (({i // i ∈ B} → X) × E))
      (({i // i ∈ A} → X) × (({i // i ∈ B} → X) × E)) ℂ :=
  Matrix.of fun p q => ∑ z : {i // i ∉ A ∧ i ∉ B} → X,
    ρ (glue2 A B p.1 p.2.1 z, p.2.2) (glue2 A B q.1 q.2.1 z, q.2.2)

/-- The marginal `ρ_E` of `ρ_{X^nE}`. -/
def margE (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ) : Matrix E E ℂ := ptraceLeft ρ

/-- `X_{>j} = X_{j+1} … X_n` for a level `j ∈ {0, …, n}`: the coordinates `i : Fin n` with
`j ≤ i` (coordinate `i` is the paper's `X_{i+1}`); `X_{>0} = X^n`, `X_{>n} = ∅`. -/
def above (n j : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => j ≤ i.val)

/-- `H(X_A|E)_{ρ/σ}` for `A ⊆ [n]` (for `A = ∅` this is `H(∅|E)_{ρ/σ}` up to the trivial
system `X_∅`). -/
noncomputable def entXE (A : Finset (Fin n)) (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ)
    (σ : Matrix E E ℂ) : EReal :=
  condEnt (margXE A ρ) σ

/-- `H(∅|E)_{ρ/σ}`, computed on the marginal `ρ_E`. -/
noncomputable def entEmptyE (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ)
    (σ : Matrix E E ℂ) : EReal :=
  emptyEnt (margE ρ) σ

/-- `H(X_j|X_B E)_ρ` for the coordinate `j : Fin n` (the paper's `X_{j+1}`) and a set `B` of
coordinates: the self-conditional entropy of the marginal on `X_j X_B E`. With `B = X_{>j}` this
is `H(X_j|X_{>j}E)_ρ`, with `B = X_{>j} ∩ S` it is `H(X_j|X_{>j∩S}E)_ρ`. -/
noncomputable def entCoord (j : Fin n) (B : Finset (Fin n))
    (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ) : EReal :=
  condEntSelf (margXXE {j} B ρ)

/-- Glue a string `x ∈ X^r` placed on the elements of `s` (in increasing order) with values `z`
on the complement of `s`. -/
def glueOrd {r : ℕ} (s : Finset (Fin n)) (h : s.card = r) (x : Fin r → X)
    (z : {i // i ∉ s} → X) : Fin n → X :=
  fun i => if hi : i ∈ s then x ((s.orderIsoOfFin h).symm ⟨i, hi⟩) else z ⟨i, hi⟩

/-- The marginal `ρ_{X_s E}` for a subset `s` of size `r`, with `X_s ∈ X^r` the concatenation of
the blocks `X_i`, `i ∈ s`, in increasing order of `i`. -/
def margXEord {r : ℕ} (s : Finset (Fin n)) (h : s.card = r)
    (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ) :
    Matrix ((Fin r → X) × E) ((Fin r → X) × E) ℂ :=
  Matrix.of fun p q => ∑ z : {i // i ∉ s} → X, ρ (glueOrd s h p.1 z, p.2) (glueOrd s h q.1 z, q.2)

/-- The state `ρ_{X_S S E} = Σ_s P_S(s) |s⟩⟨s| ⊗ ρ_{X_s E}` of the sampled blocks `X_S ∈ X^r`, the
subset `S` (a classical register) and `E`, for a subset `S` drawn independently of `X^nE` from a
distribution `P` supported on subsets of size `r`. The conditioning system is `S E`. -/
noncomputable def sampledState (P : Finset (Fin n) → ℝ) (r : ℕ)
    (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ) :
    Matrix ((Fin r → X) × (Finset (Fin n) × E)) ((Fin r → X) × (Finset (Fin n) × E)) ℂ :=
  Matrix.of fun p q =>
    if p.2.1 = q.2.1 then
      (if h : p.2.1.card = r then (P p.2.1 : ℂ) * margXEord p.2.1 h ρ (p.1, p.2.2) (q.1, q.2.2)
        else 0)
    else 0

end SampMinEnt


