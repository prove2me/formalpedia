-- Prove2me | Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
-- name    : WeldedTreeLB_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:25.606849+00:00
-- url     : https://prove2.me/theorems/99b4ea66-f4d5-5b97-a619-30e0dff8b532
-- title:
--   Finite-dimensional registers, operators, query-algorithm runs, reduced states and the trace norm
-- statement:
--   Notation shared by the mission.
--
--   - For a finite set $X$ of classical basis states, $\mathcal H(X)=\mathbb C^X$ with orthonormal basis $\{|x\rangle\}$; operators are bounded linear maps with the operator norm $\|T\|$, $T^\dagger$ the adjoint.
--   - $|u\rangle\langle v|$, the basis map $|j\rangle\mapsto|f(j)\rangle$, diagonal projectors $\sum_{x\in S}|x\rangle\langle x|$, product vectors $u\otimes v$, $U\otimes I$, $I\otimes T$, coherent control $\sum_c|c\rangle\langle c|\otimes T_c$, and $O\otimes I_W$ (an oracle acting on query registers $Q$ and an oracle-internal register $D$, identity on a workspace $W$).
--   - A query algorithm with registers $Q\times W$ applies unitaries $U_0,U_1,\dots$; its state after $j$ queries to an oracle $O$ from a joint start vector $\psi_0$ is $(U_j\otimes I)(O\otimes I_W)(U_{j-1}\otimes I)\cdots(O\otimes I_W)(U_0\otimes I)\psi_0$ (the next query prepared).
--   - The reduced state $\rho_R=\mathrm{Tr}_D|\psi\rangle\langle\psi|$ of a joint vector (subnormalized if $\|\psi\|<1$), and the trace norm $\|A\|_1=\mathrm{Tr}\sqrt{A^\dagger A}$ (sum of singular values).
--   - Bit strings $\{0,1\}^k$ with bitwise XOR $\oplus$.
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Sections 2.1-2.2, pp. 4-11 (notation)

import Mathlib

/-!
# Finite-dimensional quantum registers, operators and query algorithms

Shared notation for the mission *A quantum lower bound for path finding in welded trees*
(Carolan, Childs, Coudron, Gilani, arXiv:2609.26712v1). Every register is a finite set `X` of
classical basis states; its Hilbert space is `ℂ^X`.
-/

namespace WeldedTreeLB

open scoped ComplexConjugate

/-- The Hilbert space `ℋ(X) = ℂ^X` with orthonormal basis `{|x⟩ : x ∈ X}`. -/
abbrev Hil (X : Type) := EuclideanSpace ℂ X

/-- Bounded operators on `ℋ(X)`; `‖T‖` is the operator norm, `T * S` is composition and
`ContinuousLinearMap.adjoint T` is `T†`. -/
abbrev Op (X : Type) [Fintype X] := Hil X →L[ℂ] Hil X

variable {X Y Q W D C R : Type}

/-- The basis vector `|x⟩`. -/
noncomputable def ket [DecidableEq X] (x : X) : Hil X := EuclideanSpace.single x 1

/-- The operator with matrix `A` in the computational basis. -/
noncomputable def ofMat [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : Op X :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) A

/-- The matrix `⟨i|T|j⟩` of an operator in the computational basis. -/
noncomputable def entry [Fintype X] [DecidableEq X] (T : Op X) : Matrix X X ℂ :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm T

/-- The rank-one operator `|u⟩⟨v|`. -/
noncomputable def ketBra [Fintype X] [DecidableEq X] (u v : Hil X) : Op X :=
  ofMat fun i j => u i * conj (v j)

/-- The operator `T†`. -/
noncomputable abbrev dag [Fintype X] (T : Op X) : Op X := ContinuousLinearMap.adjoint T

/-- The operator sending the basis vector `|j⟩` to the vector `f j` (its `j`-th column). -/
noncomputable def ofColumns [Fintype X] [DecidableEq X] (f : X → Hil X) : Op X :=
  ofMat fun i j => f j i

/-- The basis-state map `|j⟩ ↦ |f j⟩`. For a bijection `f` this is a permutation unitary. -/
noncomputable def basisMap [Fintype X] [DecidableEq X] (f : X → X) : Op X :=
  ofMat fun i j => if i = f j then 1 else 0

/-- The diagonal projector `∑_{x ∈ S} |x⟩⟨x|`. -/
noncomputable def diagProj [Fintype X] [DecidableEq X] (S : X → Prop) [DecidablePred S] : Op X :=
  ofMat (Matrix.diagonal fun x => if S x then 1 else 0)

/-- The product vector `u ⊗ v`. -/
noncomputable def tens (u : Hil X) (v : Hil Y) : Hil (X × Y) :=
  WithLp.toLp 2 fun p => u p.1 * v p.2

/-- `U ⊗ I_D`: an operator on the register `R`, identity on the register `D`. -/
noncomputable def onReg [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D] (U : Op R) :
    Op (R × D) :=
  ofMat fun a b => if a.2 = b.2 then entry U a.1 b.1 else 0

/-- `I_R ⊗ T`: an operator on the register `D`, identity on the register `R`. -/
noncomputable def onDb [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D] (T : Op D) :
    Op (R × D) :=
  ofMat fun a b => if a.1 = b.1 then entry T a.2 b.2 else 0

/-- Coherent control on a register `C`: `∑_c |c⟩⟨c| ⊗ T c` on `ℋ(C) ⊗ ℋ(D)`. -/
noncomputable def ctrl [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] (T : C → Op D) :
    Op (C × D) :=
  ofMat fun a b => if a.1 = b.1 then entry (T a.1) a.2 b.2 else 0

/-- An operator on `ℋ(Q) ⊗ ℋ(D)` acting as the identity on an extra workspace register `W`:
`O ⊗ I_W` on `ℋ((Q × W) × D)`. -/
noncomputable def liftW [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] (O : Op (Q × D)) : Op ((Q × W) × D) :=
  ofMat fun a b => if a.1.2 = b.1.2 then entry O (a.1.1, a.2) (b.1.1, b.2) else 0

/-- The state of a query algorithm. The algorithm acts on its registers `Q × W` (the oracle acts
on the query register `Q` and on an oracle-internal register `D`, e.g. a database). Starting from
the joint vector `ψ₀`, it applies `U 0`; then each of its queries applies the oracle `O` followed
by the next unitary: `run U O ψ₀ j = (U_j ⊗ I)(O ⊗ I_W)(U_{j-1} ⊗ I) ⋯ (O ⊗ I_W)(U_0 ⊗ I) ψ₀`
is the state after `j` queries, with the next query prepared. -/
noncomputable def run [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] (U : ℕ → Op (Q × W)) (O : Op (Q × D)) (ψ₀ : Hil ((Q × W) × D)) :
    ℕ → Hil ((Q × W) × D)
  | 0 => onReg (U 0) ψ₀
  | j + 1 => onReg (U (j + 1)) (liftW O (run U O ψ₀ j))

/-- The reduced (partial-trace) operator on the register `R` of a joint vector on `R × D`:
`ρ_R = Tr_D |ψ⟩⟨ψ|`. It is a density matrix for a unit vector and a subnormalized positive matrix
for a vector of norm at most one. -/
noncomputable def reduced [Fintype D] (ψ : Hil (R × D)) : Matrix R R ℂ :=
  fun a b => ∑ d, ψ (a, d) * conj (ψ (b, d))

/-- The trace norm `‖A‖₁ = Tr √(A†A)`, the sum of the singular values of `A`. -/
noncomputable def traceNorm [Fintype X] [DecidableEq X] (A : Matrix X X ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- The bit strings `{0,1}^k`, with bitwise XOR `⊕`. -/
abbrev Bits (k : ℕ) := Fin k → Bool

/-- Bitwise XOR of two bit strings. -/
def bxor {k : ℕ} (z y : Bits k) : Bits k := fun i => xor (z i) (y i)

/-- `N^{a}` for real `N > 0`, written as a real power. -/
noncomputable abbrev rpow' (N : ℕ) (a : ℝ) : ℝ := (N : ℝ) ^ a

end WeldedTreeLB


