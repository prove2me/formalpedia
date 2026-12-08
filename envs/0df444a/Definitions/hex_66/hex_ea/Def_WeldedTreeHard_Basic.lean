-- Prove2me | Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic
-- name    : WeldedTreeHard_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:31.339117+00:00
-- url     : https://prove2.me/theorems/66eabeba-6286-583c-ab75-6e4634c94b8d
-- title:
--   Runs of query algorithms against database oracles, reduced states and uniform superpositions
-- statement:
--   Helpers for the whole mission. A $q$-query algorithm is the published `QueryAlg`: oracle-independent unitaries $A_0,\dots,A_q$ on the query registers $X\otimes Y$ and a finite workspace $W$, started in an input-independent state (the paper's $|0\rangle$).
--   - `liftAlgU`, `liftOracle`, `liftOracleSnd`, `liftLast`: an algorithm unitary with the identity on a database/purification register; an oracle on $X\otimes Y\otimes D$ with the identity on $W$ (also on the second factor of $P\otimes D$); $1\otimes T$.
--   - `finalDb A O d₀` $=A_qOA_{q-1}\cdots OA_0|0\rangle_A|d_0\rangle$ (and `finalSeqDb` with a different oracle at each query); `finalSeq` the same with standard oracles (matrices).
--   - `densityOf ψ` $=|\psi\rangle\langle\psi|$, `traceOut Ψ` $=\mathrm{Tr}_P\,\rho(|\Psi\rangle)$, `avgMat` the uniform average of matrices.
--   - `unifState A` $=|A|^{-1/2}\sum_{a\in A}|a\rangle$.
--
--   **Formalization Note** States are vectors of `EuclideanSpace ℂ X` (published `Hil`); operators are continuous linear maps, built from images of basis vectors with the published `ofBasis`/`partImg`.
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Section 2, pp. 5-8 (query model, |ψ^(cpO)_q⟩, ρ^(cpO)_A), and Observation 2.6, p. 8 (|A⟩)

import Mathlib
import Definitions.hex_f6.hex_18.Def_QAlgorithms_Defs_Query
import Definitions.hex_45.hex_56.Def_WeldedPath_Supplement_cpWT

set_option autoImplicit false

/-!
# Registers, runs of query algorithms against database oracles, reduced states

Shared helpers of the mission *Hardness of Pathfinding in a Welded Tree* (Miloschewsky and Podder,
arXiv:2609.20651v1, §2, pp. 5–7). All Hilbert spaces are finite-dimensional (p. 5): the space with
orthonormal basis `{|x⟩ : x ∈ X}` is the published `WeldedPath.Hil X = EuclideanSpace ℂ X`, `|x⟩` is
`WeldedPath.ket x`, and operators are continuous linear maps (with the operator norm `‖·‖`).
A `q`-query algorithm is a published `QAlgorithms.QueryAlg` (oracle-independent unitaries
`A_0, …, A_q` on the query registers `X ⊗ Y` and a finite workspace `W`, input-independent start
state; p. 5). This module adds the runs of such an algorithm against an oracle that also acts on a
database (or purification) register, the reduced state of a run, and uniform superpositions.
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms

/-- Decidable equality of the basis states `|a, I⟩` of `X ⊗ Y ⊗ W ⊗ I` (query registers, workspace and
the published database register `Db l G`). -/
instance instDecEqAI {n l : ℕ} {G : WeldedInstance n} {W : Type*} [DecidableEq W] :
    DecidableEq ((QReg n × W) × Db l G) :=
  instDecidableEqProd

section Run

variable {ι κ W D : Type*} [Fintype ι] [Fintype κ] [Fintype W] [Fintype D]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq W] [DecidableEq D]

/-- An algorithm unitary `U` on the algorithm registers `(ι × κ) × W` (query input, query output,
workspace), tensored with the identity on a database or purification register `D`
(arXiv:2609.20651v1, p. 7: "The unitaries `A_i` act only on `A`, with the identity on `I`
implicit"). -/
noncomputable def liftAlgU (U : Matrix ((ι × κ) × W) ((ι × κ) × W) ℂ) :
    Hil (((ι × κ) × W) × D) →L[ℂ] Hil (((ι × κ) × W) × D) :=
  ofBasis fun p => ketTensor (act U (WeldedPath.ket p.1)) (WeldedPath.ket p.2)

/-- An oracle `O` acting on the query registers `ι × κ` and a register `D`, tensored with the
identity on the workspace `W`. -/
noncomputable def liftOracle (O : Hil ((ι × κ) × D) →L[ℂ] Hil ((ι × κ) × D)) :
    Hil (((ι × κ) × W) × D) →L[ℂ] Hil (((ι × κ) × W) × D) :=
  ofBasis fun p => partImg O (p.1.1, p.2) fun q => ((q.1, p.1.2), q.2)

/-- An oracle `O` acting on the query registers `ι × κ` and the second component `D` of a register
pair `P × D`, tensored with the identity on the workspace `W` and on `P` (used for `cpO · I` and
`cpWT · I_P`, where `I` maps the purification register `P` into `P ⊗ I`). -/
noncomputable def liftOracleSnd {P : Type*} [Fintype P] [DecidableEq P]
    (O : Hil ((ι × κ) × D) →L[ℂ] Hil ((ι × κ) × D)) :
    Hil (((ι × κ) × W) × (P × D)) →L[ℂ] Hil (((ι × κ) × W) × (P × D)) :=
  ofBasis fun p => partImg O (p.1.1, p.2.2) fun q => ((q.1, p.1.2), (p.2.1, q.2))

/-- An operator `T : H(P) → H(P')` on the last register, tensored with the identity on the
algorithm registers: `1_A ⊗ T`. -/
noncomputable def liftLast {R P P' : Type*} [Fintype R] [Fintype P] [Fintype P'] [DecidableEq R]
    [DecidableEq P] (T : Hil P →L[ℂ] Hil P') : Hil (R × P) →L[ℂ] Hil (R × P') :=
  opTensor 1 T

/-- The state `A_t O_t A_{t−1} ⋯ O_1 A_0 (|start⟩ ⊗ |d₀⟩)` of the `T`-query algorithm `A` run with
the database oracles `O_1, …, O_T` (query `i + 1` uses `O i`), from the database basis state
`|d₀⟩` (arXiv:2609.20651v1, p. 7 and p. 17: `|ψ^{(cpWT)}_{A,q}⟩ := A_q cpWT ⋯ cpWT A_0 |0⟩_A |⊥⟩_I`).
The source's start state `|0⟩_A` is `A.start`. -/
noncomputable def stateSeqDb {T : ℕ} (A : QueryAlg ι κ W T)
    (O : Fin T → (Hil ((ι × κ) × D) →L[ℂ] Hil ((ι × κ) × D))) (d₀ : D) :
    Fin (T + 1) → Hil (((ι × κ) × W) × D) :=
  Fin.induction (liftAlgU (A.U 0 : Matrix _ _ ℂ) (ketTensor A.start (WeldedPath.ket d₀)))
    (fun i ψ => liftAlgU (A.U i.succ : Matrix _ _ ℂ) (liftOracle (O i) ψ))

/-- The final state of `A` run with the database oracles `O_1, …, O_T` from `|d₀⟩`. -/
noncomputable def finalSeqDb {T : ℕ} (A : QueryAlg ι κ W T)
    (O : Fin T → (Hil ((ι × κ) × D) →L[ℂ] Hil ((ι × κ) × D))) (d₀ : D) :
    Hil (((ι × κ) × W) × D) :=
  stateSeqDb A O d₀ (Fin.last T)

/-- The final state `|ψ^{(O)}_{A,T}⟩ = A_T O A_{T−1} ⋯ O A_0 |start⟩ |d₀⟩` of `A` run with the
same database oracle `O` at every query. -/
noncomputable def finalDb {T : ℕ} (A : QueryAlg ι κ W T)
    (O : Hil ((ι × κ) × D) →L[ℂ] Hil ((ι × κ) × D)) (d₀ : D) : Hil (((ι × κ) × W) × D) :=
  finalSeqDb A (fun _ => O) d₀

/-- The state `A_T O_T A_{T−1} ⋯ O_1 A_0 |start⟩` of `A` run with the standard oracles
`O_1, …, O_T` (matrices on the query registers; query `i + 1` uses `O i`), as in Lemma A.1,
arXiv:2609.20651v1, p. 50: `|ψ_{σ,T}⟩ := A_T O^{g_T}_σ A_{T−1} ⋯ A_1 O^{g_1}_σ A_0 |0⟩_A`. -/
noncomputable def finalSeq {T : ℕ} (A : QueryAlg ι κ W T) (O : Fin T → Matrix (ι × κ) (ι × κ) ℂ) :
    Hil ((ι × κ) × W) :=
  (Fin.induction (act (A.U 0 : Matrix _ _ ℂ) A.start)
    (fun i ψ => act (A.U i.succ : Matrix _ _ ℂ) (act (Matrix.kronecker (O i) (1 : Matrix W W ℂ)) ψ))
    : Fin (T + 1) → Hil ((ι × κ) × W)) (Fin.last T)

end Run

section States

variable {X P : Type*} [Fintype X] [Fintype P]

open scoped ComplexConjugate

/-- The density operator `ρ(|ψ⟩) = |ψ⟩⟨ψ|` of a pure state, as a matrix
(arXiv:2609.20651v1, p. 5). -/
noncomputable def densityOf (ψ : Hil X) : Matrix X X ℂ :=
  fun x x' => ψ x * conj (ψ x')

/-- The reduced state `Tr_P ρ(|Ψ⟩)` of a pure state of `X ⊗ P` on `X` (arXiv:2609.20651v1, p. 7,
`ρ^{(cpO)}_A = Tr_I[…]`, and (113), p. 50). -/
noncomputable def traceOut (Ψ : Hil (X × P)) : Matrix X X ℂ :=
  fun x x' => ∑ p : P, Ψ (x, p) * conj (Ψ (x', p))

/-- The uniform average `E_{s ∼ S}[ρ_s] = |S|^{-1} Σ_{s ∈ S} ρ_s` of matrices over a finite set
(for the uniformly random oracle of (17), p. 15, and (113), p. 50). -/
noncomputable def avgMat {α : Type*} (S : Finset α) (ρ : α → Matrix X X ℂ) : Matrix X X ℂ :=
  ((S.card : ℂ)⁻¹) • ∑ s ∈ S, ρ s

end States

/-- The normalized uniform superposition `|A⟩ = |A|^{-1/2} Σ_{a ∈ A} |a⟩` over a finite set `A` of
orthonormal basis labels (Observation 2.6, arXiv:2609.20651v1, p. 8). -/
noncomputable def unifState {X : Type*} [Fintype X] [DecidableEq X] (A : Finset X) : Hil X :=
  ((Real.sqrt (A.card : ℝ))⁻¹ : ℂ) • ∑ a ∈ A, WeldedPath.ket a

end WeldedTreeHard


