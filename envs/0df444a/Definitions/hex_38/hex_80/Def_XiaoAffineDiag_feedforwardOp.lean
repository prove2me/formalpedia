-- Prove2me | Definitions.hex_38.hex_80.Def_XiaoAffineDiag_feedforwardOp
-- name    : XiaoAffineDiag_feedforwardOp
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:54.478155+00:00
-- url     : https://prove2.me/theorems/38804932-0265-53d8-8e6a-d70f966c4210
-- title:
--   Teleportation gadgets and the unitary rewrite $F_R=\sum_l\Pi_l\otimes R_l$ (Eq. (S51))
-- statement:
--   Registers $\mathbb A$ ($n_A$ qubits, measured) and $\mathbb B$ ($n_B$ qubits, output) form one system of $n_A+n_B$ qubits, with $\mathbb A$ first. $X\otimes Y$ is the Kronecker product on this split, and $\langle\varphi|_{\mathbb A}\otimes I_{\mathbb B}$ is the partial bra.
--
--   $Q\in\{X,Z\}$ is the readout basis of $\mathbb A$. $|x\rangle_Q$ is the $Q$-basis state: $|x\rangle$ for $Z$, and $H^{\otimes n_A}|x\rangle$ for $X$. $Q(v)$ is the $Q$-type Pauli string with support vector $v$. For logical representatives $L_1,\dots,L_k$ (the rows of $L_Q$) and a feedforward $l\mapsto R_l$ on $\mathbb B$, Eq. (S51) defines
--   $$\Pi_l=\prod_j\frac{I+(-1)^{l_j}Q(L_j)}2,\qquad F_R=\sum_{l\in\mathbb F_2^k}\Pi_l\otimes R_l.$$
--
--   The two gadgets of Fig. S3 are:
--   - **state teleportation**: readout $X$, and Pauli feedforward $R_l=Z\big(\sum_jl_j\bar z_j\big)$;
--   - **gate teleportation** of a diagonal gate $D$ given as a product of diagonal generators of level $\le3$: readout $Z$, and $R_l=D\,X\big(\sum_jl_j\bar x_j\big)D^\dagger$.
--
--   **Formalization Note** A gadget is encoded for the word RAM as its type, then $k$, the representatives, and, for gate teleportation, the gate list of $D$.
-- source:
--   Xiao, Hangleiter, Bonilla Ataides, Mehta, Menon, Lukin, Gullans, Efficient fidelity simulation of high-rate magic distillation circuits, arXiv:2610.03605v1, Section S5.1-S5.2, Eqs. (S51)-(S62), SM pp. 13-15 (PDF pp. 20-22)

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings

/-!
# Teleportation gadgets and the unitary rewrite `F_R = Σ_l Π_l ⊗ R_l`

arXiv:2610.03605v1, Section S5.1–S5.2, Eqs. (S51)–(S62), SM pp. 13–15 (PDF pp. 20–22).

* Registers `A` (`n_A` qubits, measured) and `B` (`n_B` qubits, output) form `n_A + n_B` qubits;
  `A` is the first block. `A ⊗ B` is the Kronecker product on this split, `⟨φ|_A ⊗ I_B` the partial
  bra.
* `Q ∈ {X, Z}` is the readout basis of `A`; `|x⟩_Q` the `Q`-basis state (`|x⟩` for `Z`,
  `H^{⊗n_A}|x⟩` for `X`); `Q(v)` the `Q`-type Pauli string with support vector `v`.
* For logical representatives `L_1, …, L_k ∈ ℤ₂^{n_A}` (rows of `L_Q`):
  `Π_l = ∏_j (I + (−1)^{l_j} Q(L_j))/2` and `F_R = Σ_{l ∈ 𝔽₂^k} Π_l ⊗ R_l` (Eq. (S51)).
* The two gadgets of Fig. S3: state teleportation (`Q = X`, `R_l = Z(Σ_j l_j z̄_j)`) and gate
  teleportation of a diagonal `D` given by a circuit of diagonal generators
  (`Q = Z`, `R_l = D X(Σ_j l_j x̄_j) D†`).
-/

open Matrix

namespace XiaoAffineDiag

/-- The `A`-part of a bit string of `n_A + n_B` qubits. -/
def splitA {nA nB : ℕ} (u : Bits (nA + nB)) : Bits nA := fun i => u (Fin.castAdd nB i)

/-- The `B`-part of a bit string of `n_A + n_B` qubits. -/
def splitB {nA nB : ℕ} (u : Bits (nA + nB)) : Bits nB := fun j => u (Fin.natAdd nA j)

/-- `X ⊗ Y` on `n_A + n_B` qubits. -/
def tensorOp {nA nB : ℕ} (X : Op nA) (Y : Op nB) : Op (nA + nB) :=
  fun u v => X (splitA u) (splitA v) * Y (splitB u) (splitB v)

/-- `|a⟩ ⊗ |b⟩`. -/
def tensorVec {nA nB : ℕ} (a : Vec nA) (b : Vec nB) : Vec (nA + nB) :=
  fun u => a (splitA u) * b (splitB u)

/-- The partial bra `⟨φ|_A ⊗ I_B`, a map from `n_A + n_B` qubits to `B`. -/
def braA {nA nB : ℕ} (φ : Vec nA) : Matrix (Bits nB) (Bits (nA + nB)) ℂ :=
  fun b u => star (φ (splitA u)) * (if splitB u = b then 1 else 0)

/-- `|a⟩⟨b|`. -/
def ketBra {n : ℕ} (a b : Vec n) : Op n := Matrix.vecMulVec a (star b)

/-- Readout basis of register `A`. -/
inductive ReadoutBasis where
  | X
  | Z
  deriving DecidableEq

/-- The `Q`-type Pauli string with support vector `v`. -/
def qPauli {n : ℕ} : ReadoutBasis → Bits n → Op n
  | .X, v => xMat v
  | .Z, v => zMat v

/-- The `Q`-basis state `|x⟩_Q`: `|x⟩` for `Z`, `H^{⊗n}|x⟩ = 2^{−n/2} Σ_y (−1)^{x·y}|y⟩` for `X`. -/
noncomputable def qBasis {n : ℕ} : ReadoutBasis → Bits n → Vec n
  | .Z, x => fun y => if y = x then 1 else 0
  | .X, x => fun y => ((Real.sqrt 2 : ℂ) ^ n)⁻¹ * signOf (x ⬝ᵥ y)

/-- `Π_l = ∏_j (I + (−1)^{l_j} P_j)/2` for commuting operators `P_j` (product in index order). -/
noncomputable def projProd {n k : ℕ} (P : Fin k → Op n) (l : Fin k → ZMod 2) : Op n :=
  (List.ofFn fun j => ((1 : ℂ) / 2) • ((1 : Op n) + signOf (l j) • P j)).prod

/-- The unitary rewrite `F_R = Σ_{l ∈ 𝔽₂^k} Π^{Q,L,A}_l ⊗ R_l` (Eq. (S51)). -/
noncomputable def feedforwardOp {nA nB k : ℕ} (Q : ReadoutBasis) (L : Fin k → Bits nA)
    (R : (Fin k → ZMod 2) → Op nB) : Op (nA + nB) :=
  ∑ l, tensorOp (projProd (fun j => qPauli Q (L j)) l) (R l)

/-- The teleportation gadgets of Fig. S3 on registers `A` (`n_A`) and `B` (`n_B`) with `k` logical
qubits: state teleportation (readout `X`, logical `X` representatives `L` on `A`, feedforward
`R_l = Z(Σ_j l_j z̄_j)` on `B`) and gate teleportation of the diagonal gate `D` given by a list of
diagonal generators (readout `Z`, logical `Z` representatives `L` on `A`,
`R_l = D X(Σ_j l_j x̄_j) D†`). -/
inductive Gadget (nA nB k : ℕ) where
  | stateTel (L : Fin k → Bits nA) (zbar : Fin k → Bits nB)
  | gateTel (L : Fin k → Bits nA) (xbar : Fin k → Bits nB) (D : List (Gate nB))

/-- Readout basis of a gadget. -/
def Gadget.Q {nA nB k : ℕ} : Gadget nA nB k → ReadoutBasis
  | .stateTel _ _ => .X
  | .gateTel _ _ _ => .Z

/-- Logical representatives on `A` of a gadget. -/
def Gadget.L {nA nB k : ℕ} : Gadget nA nB k → Fin k → Bits nA
  | .stateTel L _ => L
  | .gateTel L _ _ => L

/-- Feedforward `R_l` of a gadget. -/
noncomputable def Gadget.R {nA nB k : ℕ} : Gadget nA nB k → (Fin k → ZMod 2) → Op nB
  | .stateTel _ zbar, l => zMat (∑ j, l j • zbar j)
  | .gateTel _ xbar D, l =>
      seqProd (D.map Gate.mat) * xMat (∑ j, l j • xbar j) * (seqProd (D.map Gate.mat))ᴴ

/-- Well-formed gadget: the gate-teleported `D` is a product of diagonal generators of level `≤ 3`. -/
def Gadget.WF {nA nB k : ℕ} : Gadget nA nB k → Prop
  | .stateTel _ _ => True
  | .gateTel _ _ D => ∀ g ∈ D, (∃ q a, g = Gate.Diag q a) ∧ g.IsAD 3

/-- Encode a gadget. -/
def encGadget {nA nB k : ℕ} : Gadget nA nB k → List ℤ
  | .stateTel L zbar =>
      [0, (k : ℤ)] ++ (List.ofFn fun j => encBits (L j)).flatten ++
        (List.ofFn fun j => encBits (zbar j)).flatten
  | .gateTel L xbar D =>
      [1, (k : ℤ)] ++ (List.ofFn fun j => encBits (L j)).flatten ++
        (List.ofFn fun j => encBits (xbar j)).flatten ++ [(D.length : ℤ)] ++ (D.map encGate).flatten

end XiaoAffineDiag


