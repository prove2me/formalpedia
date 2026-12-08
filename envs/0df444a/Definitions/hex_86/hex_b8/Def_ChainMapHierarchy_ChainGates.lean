-- Prove2me | Definitions.hex_86.hex_b8.Def_ChainMapHierarchy_ChainGates
-- name    : ChainMapHierarchy_ChainGates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:26.547948+00:00
-- url     : https://prove2.me/theorems/86b81238-9412-53b8-b173-e55382d4b19c
-- title:
--   The physical gates $U^\varphi_{CZ}$, $U^\psi_{CNOT}$, $U^f_{C^{\ell-1}Z}$ of chains and the logical CZ/CNOT patterns of chain maps
-- statement:
--   * $U^\varphi_{CZ}=\prod_{e\in B(C_0)}CZ^{CD}_{e,\varphi_0(e)}=(-1)^{n^D_\alpha\varphi_0^{\alpha\beta}n^C_\beta}$ for a $0$-chain $\varphi$ of $[C^\bullet,D_\bullet]$ (Eqs. (22), (52), (62));
--   * $U^\psi_{CNOT}=\prod_{e\in B(C_0)}\mathrm{CNOT}^{CD}_{e,\psi_0(e)}$, $|y_C,y_D\rangle\mapsto|y_C,y_D+\psi_0(y_C)\rangle$, for a $0$-chain $\psi$ of $[C^\bullet,D^\bullet]$ (Eqs. (22), (63));
--   * $U^f_{C^{\ell-1}Z}=\exp(i\pi f^{\alpha_1\cdots\alpha_\ell}n_{\alpha_1}\cdots n_{\alpha_\ell})$, the product of the physical $C^{\ell-1}Z$ gates over the tuples of qubits with $f^{e_1\cdots e_\ell}_{0\cdots0}\neq0$, for a $0$-chain $f$ of $[C[\ell]]$ (Eqs. (69)-(70));
--   * the logical CZ pattern $\Phi_*^{\beta\alpha}=L^\beta_D(\varphi_0(\mathrm{xrep}^C_\alpha))$ (coefficient of $L^D_\beta$ in $\varphi_*(L^\alpha_C)$) and the logical CNOT pattern $\Psi_*^{\beta\alpha}=\psi_0(\mathrm{xrep}^C_\alpha)(\mathrm{zrep}^D_\beta)$ (Eqs. (21), (24)-(25)).
-- source:
--   Sahay, Long, Khemani, Computing with qLDPC Codes by Climbing the Chain Map Hierarchy, arXiv:2609.02999v1, Eqs. (21)-(25), (52), (62)-(63), (69)-(71), pp. 12-13, 18, 21, 24

import Mathlib
import Definitions.hex_49.hex_96.Def_ChainMapHierarchy_CSSCode

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Classical

namespace ChainMapHierarchy

/-!
# Physical gates of chains of the chain map hierarchy

arXiv:2609.02999v1, Eqs. (21)-(25) (pp. 12-13), (52), (62)-(63) (pp. 18, 21), (69)-(71), (79)
(pp. 24-25).

* `czGate C D φ` is `U^φ_CZ = ∏_{e ∈ B(C_0)} CZ^{CD}_{e, φ_0(e)} = (-1)^{n^D_α φ_0^{αβ} n^C_β}`
  for a `0`-chain `φ` of `[C^•, D_•]` (Eqs. (22), (52), (62)).
* `cnotGate C D ψ` is `U^ψ_CNOT = ∏_{e ∈ B(C_0)} CNOT^{CD}_{e, ψ_0(e)}` for a `0`-chain `ψ` of
  `[C^•, D^•]` (Eqs. (22), (63)): `|y_C, y_D⟩ ↦ |y_C, y_D + ψ_0(y_C)⟩`.
* `codeGate n C f` is `U^f_{C^{ℓ-1}Z} = exp(iπ f^{α_1⋯α_ℓ} n_{α_1} ⋯ n_{α_ℓ})` for a `0`-chain `f`
  of `[C[ℓ]]` (Eqs. (69)-(70)), using only the all-degree-zero component of `f`.
-/

open BasedComplex

/-- `U^φ_CZ` of Eq. (22) for a chain `φ` of `[C^•, D_•]`: the diagonal gate
`|y_C, y_D⟩ ↦ (-1)^{Σ_{e ∈ B(C_0), e' ∈ B(D_0)} φ_0^{e' e} y_C(e) y_D(e')} |y_C, y_D⟩`. -/
def czGate (C D : F2Complex) (φ : (chainMapComplex C D).ι → ZMod 2) :
    Op (C.Qubit ⊕ D.Qubit) :=
  phaseOp fun y => ∑ e : C.Qubit, ∑ e' : D.Qubit, φ (e.1, e'.1) * y (Sum.inl e) * y (Sum.inr e')

/-- The `X`-image `ψ_0(y_C) = Σ_e y_C(e) ψ_0(e)` (a `0`-cochain of `D`) of a configuration of the
control code, for a chain `ψ` of `[C^•, D^•]`. -/
def cnotImage (C D : F2Complex) (ψ : (ihom C.dual D.dual).ι → ZMod 2) (yC : Cfg C.Qubit) :
    Cfg D.Qubit :=
  fun e' => ∑ e : C.Qubit, ψ (e.1, e'.1) * yC e

/-- `U^ψ_CNOT` of Eq. (22) for a chain `ψ` of `[C^•, D^•]`: the product of the commuting gates
`CNOT^{CD}_{e, ψ_0(e)}` (controls in `C`, targets in `D`),
`|y_C, y_D⟩ ↦ |y_C, y_D + ψ_0(y_C)⟩`. -/
def cnotGate (C D : F2Complex) (ψ : (ihom C.dual D.dual).ι → ZMod 2) :
    Op (C.Qubit ⊕ D.Qubit) :=
  Matrix.of fun y' y =>
    if (fun e => y' (Sum.inl e)) = (fun e => y (Sum.inl e)) ∧
        (fun e' => y' (Sum.inr e')) =
          (fun e' => y (Sum.inr e')) + cnotImage C D ψ fun e => y (Sum.inl e)
    then 1 else 0

/-- `U^f_{C^{ℓ-1}Z}` of Eqs. (69)-(70) for a chain `f` of `[C[ℓ]]`, `ℓ = n + 1`: the diagonal gate
with phase `(-1)^{Σ f^{e_1⋯e_ℓ}_{0⋯0} y_1(e_1) ⋯ y_ℓ(e_ℓ)}`, i.e. the product of the physical gates
`C^{ℓ-1}Z_{e_ℓ,…,e_1}` over the tuples of qubits with `f^{e_1⋯e_ℓ}_{0⋯0} ≠ 0`. -/
def codeGate (n : ℕ) (C : Fin (n + 1) → F2Complex) (f : (iterHom n C).ι → ZMod 2) :
    Op (JQ C) :=
  phaseOp fun y => ∑ x, physTensor n C f x * ∏ j, cfgExt y j (tupleOf n C x j)

/-- The logical `CZ` pattern of a chain map `φ : C^• → D_•` in chosen logical bases:
`Φ_*^{βα}` = coefficient of `L^D_β` in `φ_*(L^α_C) ∈ H_0(D)`, i.e. `L^β_D(φ_0(xrep^C_α))`. -/
def logCZ {C D : F2Complex} (LC : LogicalBasis C) (LD : LogicalBasis D)
    (φ : (chainMapComplex C D).ι → ZMod 2) (β : Fin LD.k) (α : Fin LC.k) : ZMod 2 :=
  D.pair (LD.xrep β) (applyMap φ (LC.xrep α))

/-- The logical `CNOT` pattern of a chain map `ψ : C^• → D^•` in chosen logical bases:
`Ψ_*^{βα}` = coefficient of `L^β_D` in `ψ_*(L^α_C) ∈ H^0(D)`, i.e. `ψ_0(xrep^C_α)(zrep^D_β)`. -/
def logCNOT {C D : F2Complex} (LC : LogicalBasis C) (LD : LogicalBasis D)
    (ψ : (ihom C.dual D.dual).ι → ZMod 2) (β : Fin LD.k) (α : Fin LC.k) : ZMod 2 :=
  D.pair (applyMap ψ (LC.xrep α)) (LD.zrep β)

end ChainMapHierarchy


