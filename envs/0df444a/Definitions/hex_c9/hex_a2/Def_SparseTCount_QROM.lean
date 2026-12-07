-- Prove2me | Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM
-- name    : SparseTCount_QROM
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:30.260489+00:00
-- url     : https://prove2.me/theorems/c9a20486-0d6f-54af-82c4-102d105c15cd
-- title:
--   QROM, sparse QROM, promised sparse QROM and their adaptive implementations
-- statement:
--   Let $d=(d_x)_{x\in\{0,1\}^n}$ be a data vector with entries $d_x\in\{0,1\}^m$, and $\operatorname{supp}(d)=\{x: d_x\neq0^m\}$. The data vector is $s$-sparse if $|\operatorname{supp}(d)|\le s$ (Definition 2.5). Registers are the address $I$ ($n$ qubits), the output $O$ ($m$ qubits) and $a$ ancillas.
--
--   1. **Exact unitary implementation** on a set of addresses $S$: a unitary Clifford+T circuit $W$ with
--   $$W|x\rangle|0^m\rangle|0^a\rangle=|x\rangle|d_x\rangle|0^a\rangle\qquad\text{for every }x\in S.$$
--   For $S=\{0,1\}^n$ this is the QROM $O_d$ (Definition 2.5); for $S=\operatorname{supp}(d)$ the promised sparse QROM $O^{\mathrm{prom}}_d$ (Definition 2.8).
--   2. **Adaptive implementation with error $\varepsilon$** (Definitions 2.9, 2.10). Let $\mathcal H_S=\operatorname{span}\{|x\rangle|0^m\rangle|0^a\rangle:x\in S\}$ and $\Phi_d(\rho)=O_d\rho O_d^\dagger$. An adaptive Clifford+T circuit $\mathcal A_d$ on these registers with channel $\mathcal E_d$ is an adaptive implementation with error $\varepsilon$ if
--   $$\big\|\mathcal E_d|_{\mathcal H_S}-\Phi_d\big\|_\diamond\le\varepsilon .$$
--   $S=\{0,1\}^n$ gives an adaptive QROM, $S=\operatorname{supp}(d)$ an adaptive promised sparse QROM. The implementation is exact when $\varepsilon=0$; its cost is the expected T count $T_{\mathcal H_S}(\mathcal A_d)$.
--
--   These are the objects of the QROM upper and lower bounds (Sections 3 and 5.1).
--
--   **Formalization Note** On operators supported on $\mathcal H_S$, $\Phi_d$ is computed with the partial isometry $|x\rangle|0^m\rangle|0^a\rangle\mapsto|x\rangle|d_x\rangle|0^a\rangle$ ($x\in S$), so it does not depend on how $O_d$ is extended to other inputs.
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Definitions 2.5, 2.8, 2.9, 2.10 (pp. 12–13), notation p. 9

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseTCount_Circuits

namespace SparseTCount

open QAlgorithms

/-!
# QROM, sparse QROM and promised sparse QROM (arXiv:2607.28260v2, §2.2, pp. 12–13)

A data vector `d = (d_x)_{x ∈ {0,1}^n}` has `m`-bit entries. The registers of a QROM
implementation are the address `I` (`n` wires), the output `O` (`m` wires) and `a` ancillas, in
this order: the basis state `|x⟩|z⟩|w⟩` is `reg3 x z w`.
-/

/-- A data vector `d : {0,1}^n → {0,1}^m` (Definition 2.5, p. 12). -/
abbrev DataVec (n m : ℕ) : Type := Qubits n → Qubits m

/-- `supp(d) = {x : d_x ≠ 0^m}` (p. 9). `d` is `s`-sparse when `|supp(d)| ≤ s` (Definition 2.5). -/
noncomputable def supp {n m : ℕ} (d : DataVec n m) : Finset (Qubits n) := by
  classical exact Finset.univ.filter fun x => d x ≠ zeros m

/-- The basis state `|x⟩_I |z⟩_O |w⟩_anc` on `n + m + a` wires. -/
def reg3 {n m a : ℕ} (x : Qubits n) (z : Qubits m) (w : Qubits a) : Qubits (n + m + a) :=
  Fin.append (Fin.append x z) w

/-- An exact unitary implementation of the QROM for `d` on the addresses in `S`
(Definitions 2.5 and 2.8): `W |x⟩|0^m⟩|0^a⟩ = |x⟩|d_x⟩|0^a⟩` for every `x ∈ S`, with the `a`
ancillas returned clean. `S = univ` is the QROM `O_d`; `S = supp d` the promised sparse QROM
`O^prom_d`. Nothing is required on other inputs. -/
def IsExactQROMCircuit {n m a : ℕ} (W : UCircuit (n + m + a)) (d : DataVec n m)
    (S : Set (Qubits n)) : Prop :=
  ∀ x ∈ S, ∀ y : Qubits (n + m + a),
    W.unitary y (reg3 x (zeros m) (zeros a)) = if y = reg3 x (d x) (zeros a) then 1 else 0

/-- The valid inputs `{|x⟩|0^m⟩|0^a⟩ : x ∈ S}`; their span is `H` (`S = univ`, Definition 2.9) or
`H_S` (`S = supp d`, Definition 2.10). -/
def qromInputs {n m a : ℕ} (S : Set (Qubits n)) : Set (Qubits (n + m + a)) :=
  {y | ∃ x ∈ S, y = reg3 x (zeros m) (zeros a)}

open Classical in
/-- The ideal QROM restricted to the valid inputs: the partial isometry
`|x⟩|0^m⟩|0^a⟩ ↦ |x⟩|d_x⟩|0^a⟩` (`x ∈ S`), zero on the orthogonal complement. On operators supported
on `span(qromInputs S)` the ideal channel `Φ_d(ρ) = O_d ρ O_d†` equals `ρ ↦ V ρ V†` for this `V`,
whatever unitary extension `O_d` is chosen. -/
noncomputable def qromIdeal {n m a : ℕ} (d : DataVec n m) (S : Set (Qubits n)) :
    Matrix (Qubits (n + m + a)) (Qubits (n + m + a)) ℂ :=
  Matrix.of fun y z =>
    if ∃ x ∈ S, z = reg3 x (zeros m) (zeros a) ∧ y = reg3 x (d x) (zeros a) then 1 else 0

/-- Definitions 2.9 and 2.10 (pp. 12–13): the adaptive Clifford+T circuit `A` on `n + m + a` wires
is an adaptive implementation with error `ε` of the QROM for `d` on the addresses `S`:
`‖E_d|_{H_S} − Φ_d‖_⋄ ≤ ε` (unnormalized diamond norm). `S = univ` gives an adaptive QROM
(Definition 2.9), `S = supp d` an adaptive promised sparse QROM (Definition 2.10). Exact means
`ε = 0`. Its cost is `expTOn A (qromInputs S)`. -/
def IsAdaptiveQROM {n m a : ℕ} (A : ACircuit (n + m + a)) (d : DataVec n m) (S : Set (Qubits n))
    (ε : ℝ) : Prop :=
  DiamondCloseOn A (qromInputs S) (qromIdeal d S) ε

end SparseTCount


