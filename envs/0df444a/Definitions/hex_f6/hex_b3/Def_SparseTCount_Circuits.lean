-- Prove2me | Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits
-- name    : SparseTCount_Circuits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:54.38751+00:00
-- url     : https://prove2.me/theorems/f6b35d2e-f0e4-5523-908d-f7aea0e00e02
-- title:
--   Clifford+T circuits, adaptive circuits, expected T count $T_\mathcal H$, restricted diamond-norm error and preparation within trace distance
-- statement:
--   Registers of $q$ qubits have computational basis $\{0,1\}^q$; operators are complex matrices indexed by bit strings.
--
--   1. **Clifford+T circuits** (Definition 2.1). A unitary Clifford+T circuit on $q$ wires is a sequence of gates $H$, $S$, $\mathrm{CNOT}$ and $T=\mathrm{diag}(1,e^{i\pi/4})$ on distinct wires; its **T count** is the number of $T$ gates. Ancillas are wires of the register; correctness predicates require them to start and end in $|0\rangle$.
--   2. **Adaptive Clifford+T circuits** (p. 10). A finite tree whose nodes apply a gate of $\{H,S,\mathrm{CNOT},T\}$, measure one wire in the computational basis, or stop; later operations may depend on all earlier outcomes. A measurement record $r$ determines a Kraus operator $K_r$, and the circuit implements the channel $\mathcal A(\rho)=\sum_r K_r\rho K_r^\dagger$ on all its wires.
--   3. **Expected T count.** For an input density operator $\rho$ (ancillas included),
--   $$T_\rho(\mathcal A)=\sum_r \operatorname{Tr}\big[K_r\rho K_r^\dagger\big]\,T_r,$$
--   where $T_r$ is the number of $T$ gates on branch $r$. For a subspace $\mathcal H$ spanned by basis states, $T_{\mathcal H}(\mathcal A)=\sup_{\rho\in D(\mathcal H)}T_\rho(\mathcal A)$, the supremum over density operators supported on $\mathcal H$. The worst-case T count is $\max_r T_r$.
--   4. **Restricted diamond-norm error** (p. 9 and Definitions 2.9–2.10). For $\mathcal H$ spanned by basis states and an operator $V$, $\|\mathcal A|_{\mathcal H}-\Phi\|_\diamond\le\varepsilon$ with $\Phi(X)=VXV^\dagger$ means: for every $k\ge1$ and every operator $X$ on $\mathbb C^k\otimes\mathbb C^{2^q}$ supported on $\mathbb C^k\otimes\mathcal H$,
--   $$\big\|(\mathrm{id}_k\otimes\mathcal A)(X)-(\mathrm{id}_k\otimes\Phi)(X)\big\|_1\le\varepsilon\,\|X\|_1 .$$
--   This is the unnormalized diamond norm $\|M\|_\diamond=\sup_{k\ge1}\sup_{X\neq0}\|(M\otimes I_k)(X)\|_1/\|X\|_1$ of the paper.
--   5. **Preparation within trace distance** (p. 10). A circuit on $n+a$ wires with output $\sigma$ on input $|0^{n+a}\rangle$ prepares the $n$-qubit state $|\psi\rangle$ within error $\varepsilon$ if $\tfrac12\big\|\sigma-|\psi\rangle\langle\psi|\otimes|0^a\rangle\langle0^a|\big\|_1\le\varepsilon$.
--   6. **Realizing a unitary.** A unitary circuit on $k+w$ wires realizes the $k$-qubit operator $U$ with clean workspace if $W(|x\rangle|0^w\rangle)=(U|x\rangle)|0^w\rangle$ for all $x$. An adaptive circuit realizes $U$ exactly if its channel maps $X\otimes|0^w\rangle\langle0^w|$ to $UXU^\dagger\otimes|0^w\rangle\langle0^w|$ for every $X$; its cost is the expected T count maximized over inputs with clean workspace.
--
--   Every statement of the mission is written in these terms.
--
--   **Formalization Note** Gates, circuits and adaptive circuits are the published `QAlgorithms` / `ConstOverheadCompile` layer, the trace norm is the published `WildeQIT.traceNorm`. The diamond-norm bound is stated in universal form rather than through a supremum; $T_{\mathcal H}$ is a supremum of a nonempty set bounded by the worst-case T count.
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Definition 2.1 and the adaptive Clifford+T model (p. 10), norms (p. 9), Definitions 2.9–2.10 (pp. 12–13), Definition 4.3 (p. 26)

import Mathlib
import Definitions.hex_d5.hex_8b.Def_ConstOverheadCompile_Main_Supplement_TCount
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator

namespace SparseTCount

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement
open scoped Kronecker Matrix

/-!
# Clifford+T circuits, adaptive circuits and their cost (Li–Ou–Wang–Yao–Yuan–Zhang, §2.1)

arXiv:2607.28260v2, Definition 2.1 (p. 10), the adaptive Clifford+T model (p. 10), the trace norm
and the diamond norm (p. 9), preparation within trace-distance error (p. 10).

Registers are bit strings `Qubits q = Fin q → Bool` (wire `0` first); operators are complex
matrices indexed by them. Gates, unitary circuits and adaptive circuits are the published
`QAlgorithms` / `ConstOverheadCompile` layer; the gate set is `{H, S, CNOT, T}`.
-/

/-- Definition 2.1 (p. 10): the Clifford+T gate set `{H, S, CNOT, T}` (the published
`CliffordTS`). `H, S, CNOT` generate the Clifford group up to a global phase; `T = diag(1, e^{iπ/4})`.
`T† = T S³` costs one `T` gate. -/
abbrev CliffT : Set Gate := CliffordTS

/-- A unitary (non-adaptive) Clifford+T circuit on `q` wires: a list of gates of `{H, S, CNOT, T}`
on distinct wires, applied head first. Ancillas are wires of the register; whether they start
and end in `|0⟩` is part of each correctness predicate. -/
abbrev UCircuit (q : ℕ) : Type := Circuit CliffT q

open Classical in
/-- Definition 2.1 (p. 10): the T count of a unitary Clifford+T circuit, the number of `T` gates
appearing in it. -/
noncomputable def tCount {q : ℕ} (c : UCircuit q) : ℕ :=
  c.countP fun g => decide (g.gate = tGate)

/-- The adaptive Clifford+T model (p. 10): a finite tree whose nodes apply a gate of
`{H, S, CNOT, T}`, measure one wire in the computational basis (later operations may depend on all
earlier outcomes), or stop (the published `AdaptiveCircuit`). -/
abbrev ACircuit (q : ℕ) : Type := AdaptiveCircuit CliffT q

/-- The channel `𝒜(ρ) = Σ_r K_r ρ K_r†` of an adaptive circuit on all `q` wires (p. 10), summed
over the root-to-leaf measurement records `r`; `ρ` already contains the clean ancillas. -/
noncomputable def ACircuit.apply {q : ℕ} (A : ACircuit q)
    (ρ : Matrix (Qubits q) (Qubits q) ℂ) : Matrix (Qubits q) (Qubits q) ℂ :=
  ((AdaptiveCircuit.krausList A).map fun K => K * ρ * Kᴴ).sum

/-- The expected T count `T_ρ(𝒜) = Σ_r Tr[K_r ρ K_r†] T_r` on the input density operator `ρ`
(p. 10): each `T` gate contributes the probability of reaching it (the published
`expectedCountIn {T}`). -/
noncomputable def ACircuit.expT {q : ℕ} (A : ACircuit q) (ρ : Matrix (Qubits q) (Qubits q) ℂ) : ℝ :=
  AdaptiveCircuit.expectedCountIn {tGate} A ρ

/-- The worst-case T count of an adaptive circuit: the largest number of `T` gates on any branch
(used for "T count … for every choice of the classical randomness", Theorem 3.4). -/
noncomputable def ACircuit.maxT {q : ℕ} (A : ACircuit q) : ℕ :=
  AdaptiveCircuit.maxCountIn {tGate} A

/-- The all-zero bit string `0^k`. -/
def zeros (k : ℕ) : Qubits k := fun _ => false

open Classical in
/-- The orthogonal projector onto the span of the computational basis states in `B`. -/
noncomputable def basisProj {q : ℕ} (B : Set (Qubits q)) : Matrix (Qubits q) (Qubits q) ℂ :=
  Matrix.diagonal fun x => if x ∈ B then 1 else 0

/-- `ρ ∈ D(H)` for `H = span{|x⟩ : x ∈ B}`: a density operator (positive semidefinite, trace one)
supported on `H` (`P_H ρ = ρ`, hence also `ρ P_H = ρ`). -/
def IsDensityOn {q : ℕ} (B : Set (Qubits q)) (ρ : Matrix (Qubits q) (Qubits q) ℂ) : Prop :=
  WildeQIT.IsDensityOperator ρ ∧ basisProj B * ρ = ρ

/-- `T_H(𝒜) = sup_{ρ ∈ D(H)} T_ρ(𝒜)` (p. 10) for `H = span{|x⟩ : x ∈ B}`: the expected T count
maximized over valid inputs. The set is bounded by the worst-case T count `maxT`, and nonempty
whenever `B` is. -/
noncomputable def expTOn {q : ℕ} (A : ACircuit q) (B : Set (Qubits q)) : ℝ :=
  sSup ((fun ρ => A.expT ρ) '' {ρ | IsDensityOn B ρ})

/-- `‖𝒜|_H − Φ‖_⋄ ≤ ε` with the unnormalized diamond norm of p. 9,
`‖M‖_⋄ = sup_{k ≥ 1} sup_{X ≠ 0} ‖(M ⊗ I_k)(X)‖₁ / ‖X‖₁`, for `H = span{|x⟩ : x ∈ B}`: for every
reference dimension `k ≥ 1` and every operator `X` supported on `ℂ^k ⊗ H`,
`‖(id_k ⊗ 𝒜)(X) − (id_k ⊗ Φ)(X)‖₁ ≤ ε ‖X‖₁`, where the ideal map is `Φ(X) = V X V†`.
(The reference system is written first; the trace norm is invariant under reordering factors.) -/
def DiamondCloseOn {q : ℕ} (A : ACircuit q) (B : Set (Qubits q))
    (V : Matrix (Qubits q) (Qubits q) ℂ) (ε : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ X : Matrix (Fin k × Qubits q) (Fin k × Qubits q) ℂ,
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ basisProj B) * X *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ basisProj B) = X →
      WildeQIT.traceNorm (A.channelRef k X -
          ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V) * X * ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ V)ᴴ)
        ≤ ε * WildeQIT.traceNorm X

/-- The vector `|ψ⟩ ⊗ |0^w⟩` on `n + w` qubits (the last `w` wires in `|0⟩`). -/
def padZero {n : ℕ} (w : ℕ) (ψ : Qubits n → ℂ) : Qubits (n + w) → ℂ := fun y =>
  if ∀ j : Fin w, y (Fin.natAdd n j) = false then ψ (fun i => y (Fin.castAdd w i)) else 0

/-- The operator `X ⊗ |0^w⟩⟨0^w|` on `n + w` qubits. -/
def padOp {n : ℕ} (w : ℕ) (X : Matrix (Qubits n) (Qubits n) ℂ) :
    Matrix (Qubits (n + w)) (Qubits (n + w)) ℂ :=
  Matrix.of fun y z =>
    if (∀ j : Fin w, y (Fin.natAdd n j) = false) ∧ (∀ j : Fin w, z (Fin.natAdd n j) = false) then
      X (fun i => y (Fin.castAdd w i)) (fun i => z (Fin.castAdd w i))
    else 0

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def pureDM {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)

/-- The all-zero input `|0^q⟩⟨0^q|`. -/
def zeroDM (q : ℕ) : Matrix (Qubits q) (Qubits q) ℂ :=
  pureDM fun y => if y = zeros q then 1 else 0

/-- `ψ` is a unit vector: `Σ_x |ψ_x|² = 1`. -/
def IsUnitVec {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The support `{x : ψ_x ≠ 0}` of a vector (p. 9). -/
noncomputable def vecSupp {ι : Type} [Fintype ι] (ψ : ι → ℂ) : Finset ι := by
  classical exact Finset.univ.filter fun x => ψ x ≠ 0

/-- The Euclidean norm `‖v‖₂` of a complex vector. -/
noncomputable def vnorm {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- `v / ‖v‖₂`. -/
noncomputable def normalize {ι : Type} [Fintype ι] (v : ι → ℂ) : ι → ℂ :=
  fun i => ((vnorm v)⁻¹ : ℂ) * v i

/-- Preparation within trace-distance error (p. 10): the output `out` on `n + a` qubits satisfies
`½ ‖out − |ψ⟩⟨ψ| ⊗ |0^a⟩⟨0^a|‖₁ ≤ ε` (the ancillas must come back clean). -/
def PrepWithin {n a : ℕ} (out : Matrix (Qubits (n + a)) (Qubits (n + a)) ℂ) (ψ : Qubits n → ℂ)
    (ε : ℝ) : Prop :=
  WildeQIT.traceNorm (out - pureDM (padZero a ψ)) / 2 ≤ ε

/-- A unitary circuit on `k + w` wires implements the `k`-qubit operator `U` exactly with clean
workspace: `W(|x⟩|0^w⟩) = (U|x⟩)|0^w⟩` for every basis state `x` (hence, by linearity, for every
`|ψ⟩`). -/
def RealizesU {k w : ℕ} (W : UCircuit (k + w)) (U : Matrix (Qubits k) (Qubits k) ℂ) : Prop :=
  ∀ (x : Qubits k) (y : Qubits (k + w)),
    W.unitary y (Fin.append x (zeros w)) = padZero w (fun z => U z x) y

/-- An adaptive circuit on `k + w` wires realizes the unitary `U` exactly (Definition 4.3, p. 26):
its channel maps `X ⊗ |0^w⟩⟨0^w|` to `U X U† ⊗ |0^w⟩⟨0^w|` for every operator `X` (workspace
returned to zero). As a channel identity this fixes `U` up to a global phase. -/
def RealizesA {k w : ℕ} (A : ACircuit (k + w)) (U : Matrix (Qubits k) (Qubits k) ℂ) : Prop :=
  ∀ X : Matrix (Qubits k) (Qubits k) ℂ, A.apply (padOp w X) = padOp w (U * X * Uᴴ)

/-- The input space of a unitary realized on `k + w` wires: workspace wires in `|0⟩`. Its expected
T count, "maximized over input states" (Definition 4.3), is `expTOn A (cleanWork k w)`. -/
def cleanWork (k w : ℕ) : Set (Qubits (k + w)) := {y | ∀ j : Fin w, y (Fin.natAdd k j) = false}

end SparseTCount


