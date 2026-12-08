-- Prove2me | Definitions.hex_34.hex_a5.Def_BrandaoWitnessEnt_Multipartite
-- name    : BrandaoWitnessEnt_Multipartite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:48.968787+00:00
-- url     : https://prove2.me/theorems/34a5e39c-68d8-56b4-ad8f-f5d7b0fb8120
-- title:
--   k-partite splits, $r$-separable states, $r$-witnesses (Eq. (3)), decomposable witnesses (Eq. (6)), the witnessed entanglement (Eq. (7)), $E_{n:m}$, $E^{PPT}_{n:m}$ and separable instruments
-- statement:
--   A **$k$-partite split** has local spaces $\mathbb C^{d_1},\dots,\mathbb C^{d_k}$; operators act on $\mathbb C^{d_1}\otimes\cdots\otimes\mathbb C^{d_k}$. A **density operator** is positive semidefinite with trace one.
--
--   * A partition of the parties into blocks is a labelling of the parties; a vector is a **product across the blocks** if $\psi=\bigotimes_b\varphi_b$ with $\varphi_b$ a vector on the parties of block $b$.
--   * **$r$-witness** (Eq. (3), the paper's $(r+1)$-partite entanglement witness): a Hermitian $W$ with $\operatorname{Re}\langle\psi|W|\psi\rangle\ge0$ for every vector $\psi$ that is a product across some partition into blocks of at most $r$ parties. For $r=1$ these are the witnesses of full separability.
--   * **$r$-separable states** $\mathrm{Sep}_r$ (Eq. (1) for $r=1$): the convex hull of the pure states $|\psi\rangle\langle\psi|$, $\psi$ a unit vector that is a product across a partition into blocks of at most $r$ parties.
--   * **Partial transpose** with respect to party $l$: $\langle x|X^{T_l}|y\rangle=\langle x[l\mapsto y_l]|X|y[l\mapsto x_l]\rangle$. $W$ is **decomposable** (Eq. (6)) if $W=P+\sum_lQ_l^{T_l}$ with $P\succeq0$ and every $Q_l\succeq0$.
--   * **Witnessed entanglement** (Eq. (7)) of a set $M$ of operators: $E(\rho)=\max\{0,-\inf_{W\in M}\operatorname{Re}\operatorname{Tr}(W\rho)\}$. At separability level $r$ and for a set $C$: $M=\mathcal W_r\cap C$, with $\mathcal W_r$ the $r$-witnesses.
--   * $E_{n:m}$ (p. 4): $C=\{W:-nI\preceq W\preceq mI\}$. $E^{PPT}_{n:m}$: $C$ is the set of decomposable $W$ with $-nI\preceq W\preceq mI$.
--   * **Separable instrument** (Eq. (19)): outcomes $i=1,\dots,N$, each with Kraus operators $A_{ij}=A^1_{ij}\otimes\cdots\otimes A^k_{ij}$, $A^l_{ij}:\mathbb C^{d_l}\to\mathbb C^{d'_l}$, $j=1,\dots,K$, with $\sum_{i,j}A_{ij}^\dagger A_{ij}\preceq I$. Outcome $i$ has probability $p_i=\operatorname{Tr}\sum_jA_{ij}\rho A_{ij}^\dagger$ and conditional state $\rho'_i=\sum_jA_{ij}\rho A_{ij}^\dagger/p_i$. Every LOCC protocol is such an instrument.
--
--   **Formalization Note** Basis configurations are `Config d = (l : Fin k) → Fin (d l)`. Partitions are labellings `blk : Fin k → Fin k` with blocks of size at most `r` (`BlocksLE`); a partition of $k$ parties has at most $k$ blocks. The witness condition is required for all vectors, not only unit vectors, which is the same condition because it is homogeneous. `witnessedEntOf M ρ = max 0 (−sInf {Re Tr(Wρ) | W ∈ M})`. If $M=\emptyset$, Lean's `sInf ∅ = 0` gives $E=0$, which is also the value of $\max\{0,-\min\emptyset\}$. If the value set is unbounded below, `sInf` would be $0$. This does not happen for $E_{n:m}$, $E^{PPT}_{n:m}$ or a compact $M$ (the paper's standing assumption, footnote [31]): there $|\operatorname{Tr}(W\rho)|$ is bounded. `condState` is the zero matrix when $p_i=0$, and every statement weights it by $p_i=0$.
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Sec. II, pp. 2-3, Eqs. (1), (3), (6); Sec. III, pp. 3-4, Eq. (7) and Sec. III.A; proof of Proposition 1, p. 4, Eq. (19)

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-!
# k-partite splits, r-separable states, r-witnesses and the witnessed entanglement

Brandão, *Quantifying Entanglement with Witness Operators*, arXiv:quant-ph/0503152v10,
Sec. II (pp. 2-3, Eqs. (1)-(3), (5), (6)), Sec. III (pp. 3-4, Eq. (7), the families
`E_{n:m}` and `E^{PPT}_{n:m}`), and the proof of Proposition 1 (p. 4, Eq. (19)).

* A **k-partite split** has local spaces `ℂ^{d_1}, …, ℂ^{d_k}`; a basis configuration is
  `x : Config d = (l : Fin k) → Fin (d l)` and an operator is a matrix indexed by `Config d`.
* A **partition of the parties into blocks** is a labelling `blk : Fin k → β`; the block `b`
  is `{l | blk l = b}`. A vector is a **product across the blocks** if it is
  `ψ(x) = ∏_b φ_b(x|_b)` (`blockProd`). The partition has blocks of size `≤ r` (`BlocksLE`)
  when every block has at most `r` parties (Eq. (3): the sets `P^m_1, …, P^m_v`, disjoint, of
  at most `m` elements, covering `{1, …, k}`; block labels in `Fin k` suffice, since a partition
  of `k` parties has at most `k` blocks).
* An **r-witness** (the paper's `(r+1)`-partite entanglement witness, Eq. (3)) is a Hermitian
  `W` with `Re⟨ψ|W|ψ⟩ ≥ 0` for every vector `ψ` that is a product across some partition with
  blocks of size `≤ r`. (The paper quantifies over normalized vectors; the condition is
  homogeneous.)
* `SepR r`, the **r-separable states** (Eq. (1) for `r = 1`), is the convex hull of the pure
  states `|ψ⟩⟨ψ|` with `ψ` a unit vector that is a product across some partition with blocks
  of size `≤ r`. In finite dimensions this convex hull is already closed.
* `ptParty l X` is the partial transpose with respect to party `l`, and `W` is
  **decomposable** (Eq. (6)) if `W = P + Σ_l Q_l^{T_l}` with `P, Q_l ⪰ 0`.
* The **witnessed entanglement** of a set `M` of operators (Eq. (7)) is
  `E(ρ) = max {0, −inf_{W ∈ M} Re Tr(Wρ)}` (`witnessedEntOf`). With `M = W_r ∩ C` this is the
  paper's `E` for the set `C` at separability level `r` (`witnessedEnt r C`).
* `Enm r n m` is `E_{n:m}` (`C = {W | −n·I ⪯ W ⪯ m·I}`, p. 4) and `EPPTnm r n m` is
  `E^{PPT}_{n:m}` (`C` additionally the decomposable witnesses, p. 4).
* A **separable instrument** (the stand-in for an LOCC protocol, Eq. (19)): finitely many
  outcomes `i`, each with finitely many product Kraus operators
  `A_{ij} = A^1_{ij} ⊗ … ⊗ A^k_{ij}` (`A^l_{ij} : ℂ^{d_l} → ℂ^{d'_l}`) with
  `Σ_{i,j} A_{ij}† A_{ij} ⪯ I`. Outcome `i` occurs with probability
  `p_i = Tr Σ_j A_{ij} ρ A_{ij}†` and leaves the state `ρ'_i = Σ_j A_{ij} ρ A_{ij}† / p_i`.
-/

/-- Basis configurations of `ℂ^{d_1} ⊗ … ⊗ ℂ^{d_k}`. -/
abbrev Config {k : ℕ} (d : Fin k → ℕ) := (l : Fin k) → Fin (d l)

/-- Operators on `ℂ^{d_1} ⊗ … ⊗ ℂ^{d_k}`. -/
abbrev Op {k : ℕ} (d : Fin k → ℕ) := Matrix (Config d) (Config d) ℂ

/-- A density operator: positive semidefinite with trace one. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The expectation value `Re Tr(W ρ)`. -/
noncomputable def expect {ι : Type*} [Fintype ι] (W ρ : Matrix ι ι ℂ) : ℝ :=
  (W * ρ).trace.re

/-- The Loewner sandwich `−n·I ⪯ W ⪯ m·I`. -/
def InBounds {ι : Type*} [Fintype ι] [DecidableEq ι] (n m : ℝ) (W : Matrix ι ι ℂ) : Prop :=
  (W + ((n : ℂ) • (1 : Matrix ι ι ℂ))).PosSemidef ∧ (((m : ℂ) • (1 : Matrix ι ι ℂ)) - W).PosSemidef

/-- Eq. (7): the witnessed entanglement of a set `M` of operators,
`E(ρ) = max {0, −inf_{W ∈ M} Re Tr(W ρ)}`. -/
noncomputable def witnessedEntOf {ι : Type*} [Fintype ι] (M : Set (Matrix ι ι ℂ))
    (ρ : Matrix ι ι ℂ) : ℝ :=
  max 0 (-(sInf ((fun W => expect W ρ) '' M)))

/-- The vector `ψ(x) = ∏_b φ_b(x|_b)`, a product across the blocks of the partition `blk`. -/
def blockProd {k : ℕ} {d : Fin k → ℕ} {β : Type*} [Fintype β] (blk : Fin k → β)
    (φ : (b : β) → ((l : {l : Fin k // blk l = b}) → Fin (d l)) → ℂ) : Config d → ℂ :=
  fun x => ∏ b, φ b (fun l => x l.1)

/-- Every block of the partition `blk` has at most `r` parties. -/
def BlocksLE {k : ℕ} (r : ℕ) (blk : Fin k → Fin k) : Prop :=
  ∀ b : Fin k, (Finset.univ.filter (fun l => blk l = b)).card ≤ r

/-- `W` is an entanglement witness for the partition `blk`: Hermitian, with nonnegative
expectation on every vector that is a product across the blocks of `blk`. -/
def IsPartWitness {k : ℕ} {d : Fin k → ℕ} {β : Type*} [Fintype β] (blk : Fin k → β)
    (W : Op d) : Prop :=
  W.IsHermitian ∧
    ∀ φ : (b : β) → ((l : {l : Fin k // blk l = b}) → Fin (d l)) → ℂ,
      0 ≤ (star (blockProd blk φ) ⬝ᵥ (W *ᵥ blockProd blk φ)).re

/-- Eq. (3): `W` is an `r`-witness (an `(r+1)`-partite entanglement witness): Hermitian, with
nonnegative expectation on every product across a partition with blocks of size `≤ r`. -/
def IsRWitness {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (W : Op d) : Prop :=
  W.IsHermitian ∧ ∀ blk : Fin k → Fin k, BlocksLE r blk → IsPartWitness blk W

/-- Eq. (1) (`r = 1`) and its `r`-level analogue: the `r`-separable states, the convex hull of
the pure states `|ψ⟩⟨ψ|`, `ψ` a unit vector that is a product across a partition with blocks of
size `≤ r`. -/
def SepR {k : ℕ} (d : Fin k → ℕ) (r : ℕ) : Set (Op d) :=
  convexHull ℝ {σ : Op d | ∃ blk : Fin k → Fin k, BlocksLE r blk ∧
    ∃ φ : (b : Fin k) → ((l : {l : Fin k // blk l = b}) → Fin (d l)) → ℂ,
      star (blockProd blk φ) ⬝ᵥ blockProd blk φ = 1 ∧
      σ = vecMulVec (blockProd blk φ) (star (blockProd blk φ))}

/-- The partial transpose with respect to party `l`:
`⟨x|X^{T_l}|y⟩ = ⟨x[l ↦ y_l]|X|y[l ↦ x_l]⟩`. -/
def ptParty {k : ℕ} {d : Fin k → ℕ} (l : Fin k) (X : Op d) : Op d :=
  fun x y => X (Function.update x l (y l)) (Function.update y l (x l))

/-- Eq. (6): `W` is decomposable, `W = P + Σ_l Q_l^{T_l}` with `P ⪰ 0` and every `Q_l ⪰ 0`. -/
def IsDecomposable {k : ℕ} {d : Fin k → ℕ} (W : Op d) : Prop :=
  ∃ P : Op d, P.PosSemidef ∧ ∃ Q : Fin k → Op d, (∀ l, (Q l).PosSemidef) ∧
    W = P + ∑ l, ptParty l (Q l)

/-- Eq. (7) at separability level `r` for the set `C`: `M = W_r ∩ C`. -/
noncomputable def witnessedEnt {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (C : Set (Op d)) (ρ : Op d) : ℝ :=
  witnessedEntOf ({W | IsRWitness r W} ∩ C) ρ

/-- `E_{n:m}` at separability level `r` (p. 4): `C = {W | −n·I ⪯ W ⪯ m·I}`. -/
noncomputable def Enm {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (n m : ℝ) (ρ : Op d) : ℝ :=
  witnessedEnt r {W | InBounds n m W} ρ

/-- `E^{PPT}_{n:m}` at separability level `r` (p. 4): `C` is the set of decomposable `W`
(Eq. (6)) with `−n·I ⪯ W ⪯ m·I`. -/
noncomputable def EPPTnm {k : ℕ} {d : Fin k → ℕ} (r : ℕ) (n m : ℝ) (ρ : Op d) : ℝ :=
  witnessedEnt r ({W | IsDecomposable W} ∩ {W | InBounds n m W}) ρ

/-- The product operator `A^1 ⊗ … ⊗ A^k : ℂ^{d_1} ⊗ … ⊗ ℂ^{d_k} → ℂ^{d'_1} ⊗ … ⊗ ℂ^{d'_k}`. -/
def prodOp {k : ℕ} {d d' : Fin k → ℕ} (A : (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ) :
    Matrix (Config d') (Config d) ℂ :=
  fun x y => ∏ l, A l (x l) (y l)

/-- A separable instrument with `N` outcomes and `K` product Kraus operators per outcome:
`Σ_{i,j} A_{ij}† A_{ij} ⪯ I`, `A_{ij} = ⊗_l A^l_{ij}`. -/
def IsSepInstrument {k : ℕ} {d d' : Fin k → ℕ} {N K : ℕ}
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ) : Prop :=
  ((1 : Op d) - ∑ i, ∑ j, (prodOp (A i j))ᴴ * prodOp (A i j)).PosSemidef

/-- The unnormalized post-measurement state of outcome `i`: `Σ_j A_{ij} ρ A_{ij}†`. -/
def branch {k : ℕ} {d d' : Fin k → ℕ} {N K : ℕ}
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ) (ρ : Op d)
    (i : Fin N) : Op d' :=
  ∑ j, prodOp (A i j) * ρ * (prodOp (A i j))ᴴ

/-- The probability `p_i = Tr Σ_j A_{ij} ρ A_{ij}†` of outcome `i`. -/
noncomputable def outcomeProb {k : ℕ} {d d' : Fin k → ℕ} {N K : ℕ}
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ) (ρ : Op d)
    (i : Fin N) : ℝ :=
  (branch A ρ i).trace.re

/-- The state conditional on outcome `i`: `ρ'_i = Σ_j A_{ij} ρ A_{ij}† / p_i` (the zero matrix
when `p_i = 0`; such an outcome carries weight `p_i = 0` in every statement). -/
noncomputable def condState {k : ℕ} {d d' : Fin k → ℕ} {N K : ℕ}
    (A : Fin N → Fin K → (l : Fin k) → Matrix (Fin (d' l)) (Fin (d l)) ℂ) (ρ : Op d)
    (i : Fin N) : Op d' :=
  (outcomeProb A ρ i)⁻¹ • branch A ρ i

end BrandaoWitnessEnt


