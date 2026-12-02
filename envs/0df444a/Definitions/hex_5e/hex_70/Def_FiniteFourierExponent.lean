-- Prove2me | Definitions.hex_5e.hex_70.Def_FiniteFourierExponent
-- name    : FiniteFourierExponent
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T21:42:27.167156+00:00
-- url     : https://prove2.me/theorems/5e700133-6032-57e9-b95f-92e3aa12082a
-- title:
--   Linear circuits, feedback systems and finite Fourier transforms (OpenAI's Fourier exponent challenge)
-- statement:
--   The definitions of the finite Fourier part (namespace OAI.LinearAlgebra.FiniteFourier) of OpenAI's comparator challenge `lean/ComparatorChallenges/ExactFourier.lean` (openai/math, result families 130 and 379), copied unchanged except that `import Mathlib` is narrowed to the four Mathlib modules they use (each declaration elaborates to the same term). The challenge file's two theorems in this namespace are the statements of the mission; the rest of the file, which states [`OAI.ExactFourier.main_theorem`](https://prove2.me/theorems/1b39a049-4e3b-489c-bdd4-2ad9266f4e5c), belongs to an earlier paper and is not included.
--
--   **Linear circuits.** OpenAI, p. 1: “Write $C_K(T)$ for the smallest number of gates in an acyclic linear circuit computing a matrix $T$ over a field $K$. Each gate forms $au+bv$ from two available values, with arbitrary $a,b\in K$. An output may select and scale a single input or gate value, or return zero. All logarithms in the paper are to base two.”
--
--   - A `BinaryGate K W` names two wires `left` and `right` (possibly equal) and two coefficients; its value is the left coefficient times the value of the left wire plus the right coefficient times the value of the right wire.
--   - A `Readout K W` is either `zero` or `scaled coeff wire`.
--   - A `Program K I r` is a sequence of $r$ binary gates, each reading inputs (indexed by `I`) and earlier gates only; `Program.value` evaluates the gates, the newest gate having index $0$.
--   - A `Circuit K I O s` is a program of $s$ gates with one readout for each output in `O`. Readouts are not counted. `Circuit.matrix` is the matrix whose column $i$ is the circuit's value on the $i$-th unit vector.
--   - `RealizableAtMost M S`: some circuit with at most $S$ gates has matrix $M$.
--   - `complexity M`, the paper's $C_K(M)$, is the least $S$ with `RealizableAtMost M S` (the infimum in $\mathbb N$, which is $0$ by convention if there is none).
--
--   **Feedback systems.** OpenAI, p. 2: “A system of $s$ scalar states specifies each state as a weighted sum of at most two inputs or states, with a unique solution for every input. Write $\mathcal C_s(h)$ for the $h$-input, $h$-output matrices computed in this way over $\overline K$ using at most $s$ states and the readout convention above.”
--
--   - A `Feedback K I O s` has $s$ equations, each a binary gate whose two wires are any inputs or states, and one readout per output.
--   - `gateRow` and `readRow` are the coefficient rows of a gate and of a readout (coefficients are added when both wires of a gate coincide). From them come the matrices `stateMatrix` $A$, `inputMatrix` $B$, `readState` $C$ and `readInput` $D$.
--   - `Regular` means $\det(I-A)\ne 0$; the system's matrix is $D+C(I-A)^{-1}B$; it `Realizes` $M$ if it is regular and its matrix is $M$.
--   - `FeedbackAtMost M S`: some system with at most $S$ states realizes $M$. Taken over $\overline K$ with $h$ inputs and outputs, these matrices form the paper's $\mathcal C_S(h)$.
--   - `GeometricBorderAtMost M S`: every polynomial in the matrix entries, with coefficients in $\overline K$, that vanishes on all matrices over $\overline K$ satisfying `FeedbackAtMost` with bound $S$ also vanishes at $M$. This is membership in the Zariski closure over $\overline K$.
--
--   **Fourier transforms.** OpenAI, p. 2: “Here $\exp(G)$ is the exponent of the group. The field condition gives one frequency for each character $\chi:G\to K^\times$. The forward transform sends a list $(x_g)_{g\in G}$ to the list of sums $\sum_{g\in G}\chi(g)x_g$, one for each $\chi$.” The field condition is that of Theorem 1.1 (p. 1): “Suppose $N$ is invertible in $K$ and $K$ contains a primitive root of unity of order $\exp(G_j)$ for each $j$.”
--
--   - `Character G K` is the type of homomorphisms from the additive group $G$ to the units of $K$; `characterFintype` records that there are finitely many when $G$ is finite.
--   - `fourierMatrix G K` has entry $\chi(g)$ in row $\chi$ and column $g$.
--   - `Admissible G K`: $|G|\ne 0$ in $K$, and $K$ contains a primitive root of unity of order the exponent of $G$.
--   - `inverseFourierMatrix G K` has entry $|G|^{-1}\chi(-g)$ in row $g$ and column $\chi$. This normalized form of the inverse transform is the challenge's; pages 1–2 name the inverse transform without displaying it.
--
--   **Batches and errors.** OpenAI, p. 1, Theorem 1.1: “Let $G_1,\ldots,G_J$ be finite abelian groups of common order $N\ge2$, where $J\ge1$. Suppose $N$ is invertible in $K$ and $K$ contains a primitive root of unity of order $\exp(G_j)$ for each $j$. Let $T$ be the direct sum of their Fourier transforms, choosing the forward or inverse transform independently in each block.” And p. 2, Theorem 1.2: “With $T$ as in Theorem 1.1 and $h=JN$, there are absolute constants $c,\beta,\eta>0$ with the following property. Suppose $T$ belongs to the Zariski closure over $\overline K$ of all sums $M+B+Z$ satisfying
--   $$M\in\mathcal C_s(h),\qquad \operatorname{rank}B\le\beta h,\qquad |\operatorname{supp}Z|\le\eta h\,2^{\sqrt{\log N}/8}.$$
--   Then $s\ge c\,h\sqrt{\log N}$.” Then: “The support budget counts nonzero entries in the entire $h\times h$ matrix. Taking the closure of the sums lets the feedback matrix and both corrections vary together.” (p. 2) Here $N$ is the Lean `n`, and $h=JN$ is the size of $T$.
--
--   - A `FourierBlock K n` is a finite abelian group `G` admissible for $K$, an enumeration `points` of its $n$ elements, an enumeration `frequencies` of its characters by the same $n$ indices, and a flag `inverse`.
--   - `FourierBlock.matrix` is the forward or the inverse Fourier matrix of the group, reindexed to an $n\times n$ matrix by those enumerations.
--   - `batchMatrix B` is the block-diagonal matrix of the $J$ blocks, indexed by pairs (position, block).
--   - `matrixEntryCount Z` is the number of nonzero entries of $Z$.
--   - `JointErrorBorderAtMost M S r t`: every polynomial over $\overline K$ that vanishes at $A+B+Z$ for all $A,B,Z$ over $\overline K$ with $A$ satisfying `FeedbackAtMost` with bound $S$, $\operatorname{rank}B\le r$ and at most $t$ nonzero entries in $Z$, also vanishes at $M$.
--
--   The declarations of the bundle define these objects and do not state, as separate facts, that an admissible group has exactly $|G|$ characters (the paper, p. 2: “The field condition gives one frequency for each character $\chi:G\to K^\times$.”) or that `inverseFourierMatrix` inverts `fourierMatrix`.
--
--   **The two propositions.** `FourierComplexityTheorem` (one transform, forward and inverse, with a lower bound for the feedback border without error terms) and `BatchedFourierComplexityTheorem` (the batched direct sum, with the lower bound under joint rank and support errors) are definitions of propositions; the bundle proves neither. They are the statements of the mission's two theorems. The challenge's own comment on the first calls it “Theorem 1.1”; its feedback clause corresponds to what the paper states in Theorem 1.2.
-- source:
--   OpenAI, The logarithmic exponent of finite Fourier transforms, OpenAI Math Release preprint, November 24, 2026, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf, pp. 1–2, §1 (linear circuits, Fourier transforms, feedback systems) with Theorems 1.1 and 1.2; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean (result families 130 and 379), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace OAI

namespace LinearAlgebra.FiniteFourier

/-- A binary linear gate over two previously available wires. -/
structure BinaryGate (K W : Type*) where
  left : W
  right : W
  leftCoeff : K
  rightCoeff : K

def BinaryGate.eval {K W : Type*} [Semiring K] (g : BinaryGate K W) (v : W → K) : K :=
  g.leftCoeff * v g.left + g.rightCoeff * v g.right

/-- Outputs may select and scale a wire, or output zero. -/
inductive Readout (K W : Type*) where
  | zero
  | scaled (coeff : K) (wire : W)

def Readout.eval {K W : Type*} [Semiring K] (z : Readout K W) (v : W → K) : K :=
  match z with
  | .zero => 0
  | .scaled c w => c * v w

/-- A straight-line program of precisely the displayed number of binary gates. -/
inductive Program (K I : Type*) : ℕ → Type _ where
  | nil : Program K I 0
  | step {r : ℕ} (p : Program K I r) (g : BinaryGate K (I ⊕ Fin r)) : Program K I (r + 1)

namespace Program

variable {K I : Type*} [Semiring K]

/-- Evaluation of the stored registers, with the newest value in register zero. -/
def value : {r : ℕ} → Program K I r → (I → K) → Fin r → K
  | _, .nil, _ => Fin.elim0
  | _, .step p g, x => Fin.cases (g.eval (Sum.elim x (p.value x))) (p.value x)

end Program

/-- A program together with its readouts. -/
structure Circuit (K I O : Type*) (s : ℕ) where
  program : Program K I s
  output : O → Readout K (I ⊕ Fin s)

namespace Circuit

variable {K I O : Type*} [Semiring K] {s : ℕ}

def eval (p : Circuit K I O s) (x : I → K) (o : O) : K :=
  (p.output o).eval (Sum.elim x (p.program.value x))

noncomputable def matrix (p : Circuit K I O s) : Matrix O I K := by
  classical
  exact fun o i => p.eval (Pi.single i 1) o

end Circuit

/-- Exact realization with at most the given number of gates. -/
def RealizableAtMost {K I O : Type*} [Semiring K] (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ p : Circuit K I O s, p.matrix = M

section
variable {K I O : Type*} [Semiring K]

/-- Least number of binary linear gates needed to apply a matrix. -/
noncomputable def complexity [Fintype I] [Fintype O] (M : Matrix O I K) : ℕ :=
  sInf {n | RealizableAtMost M n}
end

section FeedbackModel

open Matrix
noncomputable section

/-- A binary linear system with feedback, with inputs indexed by `I`, outputs
indexed by `O` and `s` simultaneous state equations. -/
structure Feedback (K I O : Type*) (s : ℕ) where
  equation : Fin s → BinaryGate K (I ⊕ Fin s)
  output : O → Readout K (I ⊕ Fin s)

namespace Feedback

variable {K I O : Type*} [Field K] {s : ℕ}

/-- The coefficient row of a binary equation, adding the coefficients when
both incoming wires have the same source. -/
def gateRow {W : Type*} (g : BinaryGate K W) : W → K := by
  classical
  exact Pi.single g.left g.leftCoeff + Pi.single g.right g.rightCoeff

/-- Zero or one weighted source at an output. -/
def readRow {W : Type*} (g : Readout K W) : W → K := by
  classical
  exact g.casesOn 0 (fun c w => Pi.single w c)

variable (F : Feedback K I O s)

/-- The coefficient of state `j` in the equation for state `i`. -/
def stateMatrix : Matrix (Fin s) (Fin s) K := fun i j => gateRow (F.equation i) (.inr j)

/-- The coefficient of input `j` in the equation for state `i`. -/
def inputMatrix : Matrix (Fin s) I K := fun i j => gateRow (F.equation i) (.inl j)

/-- State-to-output readout. -/
def readState : Matrix O (Fin s) K := fun o j => readRow (F.output o) (.inr j)

/-- Direct input-to-output readout. -/
def readInput : Matrix O I K := fun o j => readRow (F.output o) (.inl j)

/-- Unique solvability in determinant form. -/
def Regular : Prop := (1 - F.stateMatrix).det ≠ 0

/-- The input-output matrix at delay one. Its circuit semantics is used on
regular systems. -/
def matrix : Matrix O I K :=
  F.readInput + F.readState * (1 - F.stateMatrix)⁻¹ * F.inputMatrix

/-- Realizability by this particular regular feedback system. -/
def Realizes (M : Matrix O I K) : Prop := F.Regular ∧ F.matrix = M

end Feedback
end
end FeedbackModel

section Border
variable {K L I O : Type*} [Field K] [Field L] {s : ℕ}

/-- Matrices of regular feedback systems with at most the prescribed number of states. -/
def FeedbackAtMost (M : Matrix O I K) (S : ℕ) : Prop :=
  ∃ s ≤ S, ∃ F : Feedback K I O s, F.Realizes M

/-- Membership of the scalar-extended matrix in the Zariski closure of regular
binary feedback systems with at most `S` states. -/
def GeometricBorderAtMost (M : Matrix O I K) (S : ℕ) : Prop :=
  ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ A : Matrix O I (AlgebraicClosure K), FeedbackAtMost A S →
      MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

end Border

section Transform
/-- A multiplicative character of a group written additively. -/
abbrev Character (G K : Type*) [AddCommGroup G] [Field K] := Multiplicative G →* Kˣ

variable (G K : Type*) [AddCommGroup G] [Field K]

/-- Fourier matrix in the positive-character convention. -/
def fourierMatrix : Matrix (Character G K) G K :=
  Matrix.of fun χ g => (χ (Multiplicative.ofAdd g) : K)

variable [Fintype G]

/-- The order is invertible and the field contains a primitive root of the group exponent. -/
def Admissible : Prop :=
  (Fintype.card G : K) ≠ 0 ∧ ∃ ζ : K, IsPrimitiveRoot ζ (AddMonoid.exponent G)

attribute [local instance 10000] instIsDomain in
noncomputable instance characterFintype : Fintype (Character G K) := Fintype.ofFinite _

/-- The inverse Fourier matrix has negative-character entries scaled by `1/|G|`. -/
def inverseFourierMatrix : Matrix G (Character G K) K :=
  Matrix.of fun g χ => (Fintype.card G : K)⁻¹ * (χ (Multiplicative.ofAdd (-g)) : K)

end Transform

universe u v

/-- Theorem 1.1, including the geometric-border feedback systems in each
direction. Every order and every group and admissible field use the same
lower constant, and the upper constant depends only on the positive slack. -/
def FourierComplexityTheorem : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (G : Type u) (K : Type v) [AddCommGroup G] [Fintype G] [Field K],
      Admissible G K → 2 ≤ Fintype.card G →
      let N : ℝ := Fintype.card G
      let lower := c * N * Real.sqrt (Real.logb (2 : ℕ) N)
      let upper := C * N * (1 + Real.logb (2 : ℕ) N) ^ ((1 : ℝ) / (2 : ℕ) + ε)
      (lower ≤ complexity (fourierMatrix G K) ∧ (complexity (fourierMatrix G K) : ℝ) ≤ upper) ∧
      (lower ≤ complexity (inverseFourierMatrix G K) ∧
        (complexity (inverseFourierMatrix G K) : ℝ) ≤ upper) ∧
      ∀ S : ℕ, (GeometricBorderAtMost (fourierMatrix G K) S ∨
        GeometricBorderAtMost (inverseFourierMatrix G K) S) → lower ≤ S

noncomputable section

/-- One order-`n` transform over a common splitting field, in arbitrary coordinates. -/
structure FourierBlock (K : Type v) [Field K] (n : ℕ) where
  G : Type u
  [group : AddCommGroup G]
  [finiteGroup : Fintype G]
  admissible : Admissible G K
  points : Fin n ≃ G
  frequencies : Fin n ≃ Character G K
  inverse : Bool

attribute [instance] FourierBlock.group FourierBlock.finiteGroup

variable {K : Type v} [Field K] {n J : ℕ}

/-- The selected forward or normalized inverse transform in the given coordinates. -/
def FourierBlock.matrix (B : FourierBlock K n) : Matrix (Fin n) (Fin n) K :=
  if B.inverse then
    Matrix.reindex B.points.symm B.frequencies.symm (inverseFourierMatrix B.G K)
  else
    Matrix.reindex B.frequencies.symm B.points.symm (fourierMatrix B.G K)

/-- The direct sum of the selected transforms. Circuit gates may mix all batch indices. -/
def batchMatrix (B : Fin J → FourierBlock K n) : Matrix (Fin n × Fin J) (Fin n × Fin J) K :=
  Matrix.blockDiagonal (fun j => (B j).matrix)

/-- Number of nonzero entries of the whole transfer, including cross-block entries. -/
def matrixEntryCount {I O F : Type*} [Fintype I] [Fintype O] [Zero F] (Z : Matrix O I F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun ij : O × I => Z ij.1 ij.2 ≠ 0)).card

/-- Joint Zariski closure of a feedback transfer plus a rank error and an entrywise
sparse error. Both errors act on the whole matrix, including across batch indices. -/
def JointErrorBorderAtMost {I O : Type*} [Fintype I] [Fintype O]
    (M : Matrix O I K) (S : ℕ) (rankBudget supportBudget : ℝ) : Prop := by
  classical
  exact ∀ p : MvPolynomial (O × I) (AlgebraicClosure K),
    (∀ A B Z : Matrix O I (AlgebraicClosure K), FeedbackAtMost A S →
      (B.rank : ℝ) ≤ rankBudget →
      (matrixEntryCount Z : ℝ) ≤ supportBudget →
      MvPolynomial.eval (fun ij => (A + B + Z) ij.1 ij.2) p = 0) →
    MvPolynomial.eval (fun ij => algebraMap K (AlgebraicClosure K) (M ij.1 ij.2)) p = 0

end

/-- The joint robust statement with exact acyclic upper and lower estimates. -/
def BatchedFourierComplexityTheorem : Prop :=
  ∃ c β η : ℝ, 0 < c ∧ 0 < β ∧ 0 < η ∧ ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ),
    ∀ {J n : ℕ} (K : Type v) [Field K] (B : Fin J → FourierBlock.{u,v} K n),
      1 ≤ J → 2 ≤ n →
      let h : ℝ := J * (n : ℝ)
      let l := Real.sqrt (Real.logb (2 : ℕ) n)
      let T := batchMatrix B
      (c * h * l ≤ complexity T ∧
        (complexity T : ℝ) ≤
          C * h * (1 + Real.logb (2 : ℕ) n) ^ ((1 : ℝ) / (2 : ℕ) + ε)) ∧
      ∀ S : ℕ, JointErrorBorderAtMost T S (β * h) (η * h * (↑(2 : ℕ) : ℝ) ^ (l / (8 : ℕ))) →
        c * h * l ≤ S

end LinearAlgebra.FiniteFourier

end OAI


