-- Prove2me | Definitions.hex_cf.hex_a7.Def_ChainMapHierarchy_Surgery
-- name    : ChainMapHierarchy_Surgery
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:25.424481+00:00
-- url     : https://prove2.me/theorems/cfa75386-70f0-5260-849c-0a8629939ed9
-- title:
--   Hypergraph cluster states, the code surgery circuits of Eqs. (33) and (93), and the mapping cone stabilizers of Eq. (37)
-- statement:
--   * The **hypergraph cluster state** of $C$ lives on $B(C_{-1})\sqcup B(C_0)$ with stabilizers $X_vX_{d_0v}$ and $Z_eZ_{\partial_0e}$ (Definition III.6, Eq. (31)); its state space is their joint $+1$ eigenspace.
--   * **Code surgery** (Eq. (33)): for a $(-1)$-chain $\varphi$ of $[C^\bullet,D_\bullet]$ (a map $C[-1]^\bullet\to D_\bullet$, Eq. (32)), the gate $U^\varphi_{CZ}$ between the qubits $v\in B(C_{-1})$ and the qubits of $\varphi_0(v)\in D_0$, followed by the measurement of $B(C_{-1})$ in the $X$ basis and of $B(C_0)$ in the $Z$ basis.
--   * The **mapping cone stabilizers** of Eq. (37) on $B(C_0)\sqcup B(D_0)$: $X^C_{d_0v}Z^D_{\varphi_0(v)}$, $Z^C_{\partial_1p}$, $Z^D_{\partial_1q}$, $X^D_{d_0w}Z^C_{\varphi_1^{\mathsf T}(w)}$; Pauli operators $X_aZ_b$.
--   * **Non-Abelian surgery** (Eq. (93)): for a tuple whose outer code $C_{(i_\ell)}$ is the ancilla, a $(-1)$-chain $\varphi$ of $[C[\ell]]$ gives $C^{\ell-1}Z$ gates on an ancilla qubit $v\in B((C_{(i_\ell)})_{-1})$ and qubits $e_1,\dots,e_{\ell-1}$ of the other codes whenever the component of $\varphi$ on $v\otimes e_1\otimes\cdots\otimes e_{\ell-1}$ is nonzero.
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Definition III.6, Eqs. (31)-(37), (93), pp. 13-14, 28

import Mathlib
import Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Hypergraph cluster states, code surgery circuits and the mapping cone code

arXiv:2609.02999v1, Definition III.6 (p. 13), Eqs. (32)-(37) (p. 14), Eq. (93) (p. 28),
Appendix A 1 and A 3 (pp. 56-60).

* The hypergraph cluster state of `C` lives on the qubits `B(C_{-1}) ⊔ B(C_0)`; its elementary
  stabilizers are `X_v X_{d_0 v}` (`v ∈ B(C_{-1})`) and `Z_e Z_{∂_0 e}` (`e ∈ B(C_0)`) (Eq. (31)).
* Code surgery (Eq. (33)): a `(-1)`-chain `φ` of `[C^•, D_•]` (a map `C[-1]^• → D_•`,
  Eq. (32)) gives the gate `U^φ_CZ` between the qubits `B(C_{-1})` of the cluster state and the
  qubits of `D`; then every qubit of `B(C_{-1})` is measured in the `X` basis and every qubit of
  `B(C_0)` in the `Z` basis (rightmost first in Eq. (33)).
* Non-Abelian surgery (Eq. (93)): for a tuple `C = (C_(i1), …, C_(iℓ))` the ancilla is the outer
  code `C_(iℓ)` in its cluster state and `φ` is a `(-1)`-chain of `[C[ℓ]]`; the gate
  `U^φ_{C^{ℓ-1}Z}` acts on `B((C_(iℓ))_{-1})` and the qubits of the other codes.
-/

open BasedComplex

/-- The qubits of the hypergraph cluster state of `C`: `B(C_{-1}) ⊔ B(C_0)` (Definition III.6). -/
abbrev ClusterQ (C : F2Complex) : Type := C.BasisAt (-1) ⊕ C.Qubit

/-- The `X`-type stabilizers `X_v X_{d_0 v}`, `v ∈ B(C_{-1})` (Eq. (31)). -/
def clusterXChecks (C : F2Complex) : Set (ClusterQ C → ZMod 2) :=
  {u | ∃ v : C.BasisAt (-1),
    u = Sum.elim (Pi.single v 1) (C.toQ (C.cobdMap (C.basisVec v.1)))}

/-- The `Z`-type stabilizers `Z_e Z_{∂_0 e}`, `e ∈ B(C_0)` (Eq. (31)). -/
def clusterZChecks (C : F2Complex) : Set (ClusterQ C → ZMod 2) :=
  {u | ∃ e : C.Qubit,
    u = Sum.elim (fun v : C.BasisAt (-1) => C.bdMap (C.basisVec e.1) v.1) (Pi.single e 1)}

/-- The hypergraph cluster state space of `C`: the joint `+1` eigenspace of the stabilizers of
Eq. (31) (Definition III.6). -/
def clusterSpace (C : F2Complex) : Submodule ℂ (State (ClusterQ C)) :=
  codeSpaceOf (clusterZChecks C) (clusterXChecks C)

/-- The qubits of the surgery circuit of Eq. (33): `B(C_{-1}) ⊔ (B(C_0) ⊔ B(D_0))`. -/
abbrev SurgQ (C D : F2Complex) : Type := C.BasisAt (-1) ⊕ (C.Qubit ⊕ D.Qubit)

/-- The initial state `|ψ_anc⟩ ⊗ |ψ_D⟩` of the surgery circuit. -/
def surgInit {C : F2Complex} {Q : Type} (ψa : State (ClusterQ C)) (ψ : State Q) :
    State (C.BasisAt (-1) ⊕ (C.Qubit ⊕ Q)) :=
  fun z => ψa (Sum.elim (fun v => z (Sum.inl v)) fun e => z (Sum.inr (Sum.inl e))) *
    ψ fun q => z (Sum.inr (Sum.inr q))

/-- The gate `U^φ_CZ` of Eq. (33) for a `(-1)`-chain `φ` of `[C^•, D_•]` (a map
`C[-1]^• → D_•`, Eq. (32)): `CZ` gates between the qubit `v ∈ B(C_{-1})` and the qubits of
`φ_0(v) ∈ D_0`, `|z⟩ ↦ (-1)^{Σ_{v, e'} φ^{e' v} z_v z_{e'}} |z⟩`. -/
def surgeryCZ (C D : F2Complex) (φ : (chainMapComplex C D).ι → ZMod 2) : Op (SurgQ C D) :=
  phaseOp fun z => ∑ v : C.BasisAt (-1), ∑ e' : D.Qubit,
    φ (v.1, e'.1) * z (Sum.inl v) * z (Sum.inr (Sum.inr e'))

/-- The `X`-measurement step of Eq. (33): the Kraus map of measuring every qubit of
`B(C_{-1})` in the `X` basis with outcomes `mX`. -/
def measureAncX {C : F2Complex} {Q : Type} (mX : Cfg (C.BasisAt (-1)))
    (Φ : State (C.BasisAt (-1) ⊕ (C.Qubit ⊕ Q))) : State (C.Qubit ⊕ Q) :=
  kraus true mX Φ

/-- The `Z`-measurement step of Eq. (33): the Kraus map of measuring every qubit of `B(C_0)` in
the `Z` basis with outcomes `mZ`. -/
def measureAncZ {C : F2Complex} {Q : Type} (mZ : Cfg C.Qubit) (Φ : State (C.Qubit ⊕ Q)) :
    State Q :=
  kraus false mZ Φ

/-- The mapping cone stabilizers of Eq. (37) on the qubits `B(C_0) ⊔ B(D_0)` left after the
`X`-measurement, for a `(-1)`-chain `φ` of `[C^•, D_•]`:
`X^C_{d_0 v} Z^D_{φ_0(v)}` (`v ∈ B(C^{-1})`), `Z^C_{∂_1 p}` (`p ∈ B(C_1)`),
`Z^D_{∂_1 q}` (`q ∈ B(D_1)`), `X^D_{d_0 w} Z^C_{φ_1ᵀ(w)}` (`w ∈ B(D^{-1})`). -/
def mappingConeStabilizers (C D : F2Complex) (φ : (chainMapComplex C D).ι → ZMod 2) :
    Set (Op (C.Qubit ⊕ D.Qubit)) :=
  {O | (∃ v : C.BasisAt (-1),
        O = xOp (Sum.elim (C.toQ (C.cobdMap (C.basisVec v.1))) 0) *
          zOp (Sum.elim 0 (D.toQ (applyMap φ (C.basisVec v.1))))) ∨
      (∃ p, C.deg p = 1 ∧ O = zOp (Sum.elim (C.toQ (C.bdMap (C.basisVec p))) 0)) ∨
      (∃ q, D.deg q = 1 ∧ O = zOp (Sum.elim 0 (D.toQ (D.bdMap (D.basisVec q))))) ∨
      (∃ w : D.BasisAt (-1),
        O = xOp (Sum.elim 0 (D.toQ (D.cobdMap (D.basisVec w.1)))) *
          zOp (Sum.elim (fun c : C.Qubit => φ (c.1, w.1)) 0))}

/-- A Pauli operator `X_a Z_b` (a product of single-qubit Paulis, up to phase). -/
def pauliOp {Q : Type} [Fintype Q] (a b : Q → ZMod 2) : Op Q := xOp a * zOp b

/-- The qubits of the non-Abelian surgery circuit of Eq. (93), for a tuple `C` of length
`ℓ = n + 2` with ancilla `C_(iℓ) = C (last)`: `B(C_(iℓ),-1) ⊔ (B(C_(iℓ),0) ⊔ qubits of the other
codes)`. -/
abbrev NASurgQ (n : ℕ) (C : Fin (n + 2) → F2Complex) : Type :=
  (C (Fin.last (n + 1))).BasisAt (-1) ⊕ ((C (Fin.last (n + 1))).Qubit ⊕ JQ fun j : Fin (n + 1) => C j.castSucc)

/-- The gate `U^φ_{C^{ℓ-1}Z}` of Eq. (93) for a `(-1)`-chain `φ` of `[C[ℓ]]`,
`[C[ℓ]] = [C_(iℓ)^•, [C[ℓ-1]]_•]`: a `C^{ℓ-1}Z` gate on the ancilla qubit `v ∈ B((C_(iℓ))_{-1})`
and the qubits `e_1, …, e_{ℓ-1}` of the other codes whenever the component of `φ` on
`v ⊗ e_1 ⊗ ⋯ ⊗ e_{ℓ-1}` is nonzero. -/
def surgeryMCZ (n : ℕ) (C : Fin (n + 2) → F2Complex) (φ : (iterHom (n + 1) C).ι → ZMod 2) :
    Op (NASurgQ n C) :=
  phaseOp fun z => ∑ v : (C (Fin.last (n + 1))).BasisAt (-1), z (Sum.inl v) *
    ∑ r, physTensor n (fun j : Fin (n + 1) => C j.castSucc) (fun r' => φ (v.1, r')) r *
      ∏ j, cfgExt (fun p => z (Sum.inr (Sum.inr p))) j
        (tupleOf n (fun j : Fin (n + 1) => C j.castSucc) r j)

end ChainMapHierarchy


