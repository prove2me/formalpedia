-- Prove2me | Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates
-- name    : PerfCompQPS_Gates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:34.294644+00:00
-- url     : https://prove2.me/theorems/f9f49ef0-209b-5949-8b4e-8b57fe19a585
-- title:
--   The gate S = diag(1, i), the gate set 𝒢 = {H, X, Toffoli, S}, Hadamard counts, exact implementability and admissible gate sets
-- statement:
--   - The **phase gate** $S=\mathrm{diag}(1,i)$ and the fixed gate set $\mathcal G:=\{H,X,\mathrm{Toffoli},S\}$ of Theorem 1.3 and Corollary 1.4, as the list `Gq = [H, X, Toffoli, S]` of published gates (position 0 is $H$).
--   - For a circuit over $\mathcal G$, $h$ is its **number of Hadamard gates** (instructions whose gate is position 0).
--   - A circuit over $G$ on $k+a$ qubits **exactly implements** a $k$-qubit matrix $U$ with $a$ ancillas when $(I\otimes\langle\bar0|)\,C\,(I\otimes|\bar0\rangle)=U$; $U$ is **exactly implementable over $G$** when some such circuit exists.
--   - A gate set $G$ is **admissible** when $H$, $X$ and $\mathrm{CNOT}$ are exactly implementable over $G$ and, for every gate $g\in G$, both $g^\dagger$ and its controlled version $C(g)=|0\rangle\langle0|\otimes I+|1\rangle\langle1|\otimes g$ (the published `KTUnitary.Synth.ctrlMat`, control on qubit 0) are exactly implementable over $G$.
--
--   **Formalization Note** Gates, gate lists, instructions, circuit matrices and the gates $H$, $X$, CNOT, Toffoli are the published `QMAPerfectCompleteness.Main` objects. "Admissible" is this mission's reading of the paper's "any reasonable gateset" (p. 3) for QIP(2) and qq-QAM: it lists the exact operations the paper's constructions use (EPR pairs and their projections from $H$ and CNOT, coherent copies, the controlled branch operations $|0\rangle\langle0|\otimes V_{j+1}+|1\rangle\langle1|\otimes V^\dagger_{2r+1-j}$ of Protocol 1).
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Section 1.1, p. 3 (𝒢, S); Section 2.1, p. 10 (gateset conventions, h); p. 3 ("any reasonable gateset")

import Definitions.hex_ef.hex_a0.Def_QMAPerfectCompleteness_Main_Classes
import Definitions.hex_6a.hex_40.Def_KTUnitary_Synth_ctrlMat

open Matrix

/-!
# The gate `S`, the gate set `𝒢 = {H, X, Toffoli, S}`, Hadamard counts, and admissible gate sets

Liu and Vidick, *Achieving perfect completeness for one- and two-message quantum proof systems*,
arXiv:2609.15926v3, §1.1 (p. 3) and §2.1 (p. 10).

Gates, gate sets (lists of gates), instructions and circuit matrices are the published
`QMAPerfectCompleteness.Main` ones (a gate is an exact unitary on `arity` qubits; a circuit is a list
of instructions, the head acting first). New here: the phase gate `S = diag(1, i)`, the gate list
`Gq = [H, X, Toffoli, S]`, the number of Hadamard instructions of a circuit over `Gq`, exact implementability, and the class of
gate sets for which the QIP(2) and qq-QAM results are stated ("any reasonable gateset", p. 3).
-/

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- The matrix of the phase gate `S = diag(1, i)` (p. 3). -/
noncomputable def sMatrix : Matrix (Basis 1) (Basis 1) ℂ :=
  Matrix.of fun y x => if y = x then (if x 0 then Complex.I else 1) else 0

private theorem sum_basis_one' (f : Basis 1 → ℂ) :
    ∑ x, f x = f ![false] + f ![true] := by
  have : (Finset.univ : Finset (Basis 1)) = {![false], ![true]} := by decide
  rw [this, Finset.sum_pair (by decide)]

theorem sMatrix_mem_unitaryGroup : sMatrix ∈ Matrix.unitaryGroup (Basis 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y y'
  simp only [Matrix.mul_apply, Matrix.star_apply, sMatrix, Matrix.of_apply, sum_basis_one']
  obtain ⟨a, rfl⟩ : ∃ a, y = ![a] := ⟨y 0, by funext i; fin_cases i; rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, y' = ![b] := ⟨y' 0, by funext i; fin_cases i; rfl⟩
  cases a <;> cases b <;> simp [Complex.conj_I]

/-- The phase gate `S = diag(1, i)` (p. 3). -/
noncomputable def gateS : Gate := ⟨1, sMatrix, sMatrix_mem_unitaryGroup⟩

/-- The fixed gate set `𝒢 := {H, X, Toffoli, S}` of Theorem 1.3 and Corollary 1.4 (p. 3, p. 10), as a
list: position `0` is `H`, `1` is `X`, `2` is Toffoli, `3` is `S`. -/
noncomputable def Gq : GateSet := [gateH, gateX, gateToffoli, gateS]

/-- The number `h` of Hadamard gates in a circuit over `Gq` (§2.1 (3), p. 10; §5.1, p. 19): the
instructions whose gate is position `0` of `Gq`. -/
def hadamardCount {n : ℕ} (gs : List (Instr Gq n)) : ℕ :=
  (gs.filter fun i => i.gate.val = 0).length

/-- A circuit over `G` on `k + a` qubits exactly implements the `k`-qubit matrix `U` using `a`
ancillary qubits initialized to `|0̄⟩`: `(I ⊗ ⟨0̄|) C (I ⊗ |0̄⟩) = U`. (For a unitary `U` the ancillas
are then returned to `|0̄⟩`.) -/
def Realizes (G : GateSet) {k a : ℕ} (gs : List (Instr G (k + a)))
    (U : Matrix (Basis k) (Basis k) ℂ) : Prop :=
  ∀ y x : Basis k,
    circuitMatrix gs (Fin.append y fun _ => false) (Fin.append x fun _ => false) = U y x

/-- `U` is exactly implementable over `G` with some number of ancillary qubits. -/
def IsRealizable (G : GateSet) {k : ℕ} (U : Matrix (Basis k) (Basis k) ℂ) : Prop :=
  ∃ (a : ℕ) (gs : List (Instr G (k + a))), Realizes G gs U

/-- The admissible gate sets for which Theorems 1.1, 1.2 and 3.1 and Lemmas 2.5 and 2.6 are stated
("our results for QIP(2) and qq-QAM hold for any reasonable gateset", p. 3): `H`, `X` and `CNOT` are
exactly implementable over `G`, and for every gate `g` of `G` its inverse `g†` and its controlled
version `C(g) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ g` (the published `KTUnitary.Synth.ctrlMat`, control on qubit `0`)
are exactly implementable over `G` (with ancillas). -/
def IsAdmissibleGateSet (G : GateSet) : Prop :=
  IsRealizable G gateH.matrix ∧ IsRealizable G gateX.matrix ∧ IsRealizable G gateCNOT.matrix ∧
    (∀ g ∈ G, IsRealizable G (g.matrix)ᴴ) ∧
    (∀ g ∈ G, IsRealizable G (KTUnitary.Synth.ctrlMat g.matrix))

end PerfCompQPS


