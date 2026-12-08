-- Prove2me | Definitions.hex_39.hex_2d.Def_CoupledLayerCodes_Counts
-- name    : CoupledLayerCodes_Counts
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:53.586906+00:00
-- url     : https://prove2.me/theorems/392d12ab-35ff-525c-9d4b-6c3b25c1f5e2
-- title:
--   Logical-qubit count, redundancies and the spaces (A1)-(A12) of Appendix A
-- statement:
--   For CSS coupled-layer data on finite bases (Appendix A, pp. 30–32): the **number of logical qubits** $k=n-\dim\langle\alpha,\xi\rangle-\dim\langle\beta,\zeta\rangle$ ($=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z$); the **redundancies** among the X-stabilizers $\alpha(e_x,a_2)$, $\xi(a_1,q_2)$ (the kernel of $\mathbb F_2^{E_x\times A_2\,\oplus\,A_1\times Q_2}\to$ operators), and likewise among the Z-stabilizers; **assumption 1**: $\delta'_1$ and $d'_1$ are surjective; **assumption 2**: $d'_1(\mathrm{Ker}\,d_1)=\mathrm{Ker}\,\epsilon_x'^T$ and $\delta'_1(\mathrm{Ker}\,\delta_1)=\mathrm{Ker}\,\epsilon_z'^T$. The dimensions of the spaces (A1), (A2), (A4)–(A12) are, writing a space for its dimension,
--   (A1) $\mathrm{Ker}\,\epsilon_x'^T(A_2-\mathrm{Im}\,\delta_2^T)$; (A2) $\mathrm{Ker}\,d_1^TQ_2-\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\,\mathrm{Im}\,\delta_2$; (A4) $\mathrm{Ker}\,\epsilon_xA_2+(\mathrm{Ker}\,\epsilon'_x-\mathrm{Ker}\,\epsilon_x)\mathrm{Ker}\,\delta_2$; (A5) $(\mathrm{Ker}\,d_1\cap\mathrm{Ker}\,d'_1)Q_2+(\mathrm{Ker}\,d_1-\mathrm{Ker}\,d_1\cap\mathrm{Ker}\,d'_1)\mathrm{Ker}\,\delta_2^T$; (A6) $\mathrm{Ker}\,\epsilon_z'^T(B_2-\mathrm{Im}\,d_2^T)$; (A7) $\dim\frac{\mathrm{Ker}\,d_1^T\otimes\mathrm{Ker}\,d_2^T}{\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\otimes\mathrm{Im}\,\delta_2+\mathrm{Im}\,\delta_1\otimes\mathrm{Ker}\,d_2^T}$, computed as $\mathrm{Ker}\,d_1^T\mathrm{Ker}\,d_2^T-[\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\mathrm{Im}\,\delta_2+\mathrm{Im}\,\delta_1\mathrm{Ker}\,d_2^T-(\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\cap\mathrm{Im}\,\delta_1)\mathrm{Im}\,\delta_2]$; (A8) $(\mathrm{Ker}\,\delta_1^T-(\epsilon_z(\mathrm{Ker}\,\epsilon'_z)+\mathrm{Im}\,d_1))\mathrm{Im}\,d_2$; (A9) $\mathrm{Ker}\,\epsilon_zB_2+(\mathrm{Ker}\,\epsilon'_z-\mathrm{Ker}\,\epsilon_z)\mathrm{Ker}\,d_2$; (A10) $(\mathrm{Ker}\,\delta_1\cap\mathrm{Ker}\,\delta'_1)Q_2+(\mathrm{Ker}\,\delta_1-\mathrm{Ker}\,\delta_1\cap\mathrm{Ker}\,\delta'_1)\mathrm{Ker}\,d_2^T$; (A11) $(\epsilon_x(\mathrm{Ker}\,\epsilon'_x)\cap\mathrm{Im}\,\delta_1)\mathrm{Im}\,\delta_2$; (A12) $(\epsilon_z(\mathrm{Ker}\,\epsilon'_z)\cap\mathrm{Im}\,d_1)\mathrm{Im}\,d_2$.
--
--   **Formalization Note** All quantities are integers (`ℤ`), so no truncated subtraction occurs. `numLogical`, `redundX`, `redundZ`, `Assumption1`, `Assumption2`, `dimA1` … `dimA12`.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Appendix A, pp. 30-32

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

/-!
Counting logical qubits of the CSS coupled-layer code (Appendix A): the number of logical qubits
`k = n − rank H_X − rank H_Z`, the spaces of redundancies between stabilizers, assumptions 1 and 2,
and the dimensions of the spaces (A1), (A2), (A4)–(A12)
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Codes: Beyond Quantum Product Constructions*,
arXiv:2608.10069v1, Appendix A, pp. 30–32).
All bases are finite here.
-/

noncomputable section

namespace CoupledLayerCodes

namespace CSSCLData

variable {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
  [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
  [Fintype Ex] [Fintype Qx] [Fintype Ez] [Fintype Qz]
  (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz)

/-- The number of logical qubits of the CSS coupled-layer code (Eq. (5)):
`k = #qubits − dim ⟨X-stabilizers⟩ − dim ⟨Z-stabilizers⟩`, with the X-stabilizers `α, ξ` and the
Z-stabilizers `β, ζ` (equivalently `n − rank H_X − rank H_Z`). -/
def numLogical : ℤ :=
  (Fintype.card D.Qubit : ℤ) -
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range D.xGens)) : ℤ) -
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range D.zGens)) : ℤ)

/-- The dimension of the space of redundancies between the X-stabilizers `α(e_x,a₂)`,
`ξ(a₁,q₂)`: the kernel of `𝔽₂^{(E_x × A₂) ⊕ (A₁ × Q₂)} → Pauli`, `v ↦ ∏ (generator)^{v}`. -/
def redundX : ℤ :=
  (Module.finrank (ZMod 2)
    (LinearMap.ker (Finsupp.linearCombination (ZMod 2) D.xGens)) : ℤ)

/-- The dimension of the space of redundancies between the Z-stabilizers `β(e_z,b₂)`, `ζ(b₁,q₂)`. -/
def redundZ : ℤ :=
  (Module.finrank (ZMod 2)
    (LinearMap.ker (Finsupp.linearCombination (ZMod 2) D.zGens)) : ℤ)

/-- `dim` of a subspace, as an integer. -/
abbrev dimZ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (W : Submodule (ZMod 2) V) : ℤ :=
  (Module.finrank (ZMod 2) W : ℤ)

/-- Assumption 1 (p. 30): `δ'₁` and `d'₁` are surjective. -/
def Assumption1 : Prop :=
  Function.Surjective (lin D.KZ.δ') ∧ Function.Surjective (lin D.KX.d')

/-- Assumption 2 (p. 30): `d'₁(Ker d₁) = Ker ε'ᵀ_x` and `δ'₁(Ker δ₁) = Ker ε'ᵀ_z`. -/
def Assumption2 : Prop :=
  Submodule.map (lin D.KX.d') (LinearMap.ker (lin D.C1.d)) = perp D.KX.ε' ∧
    Submodule.map (lin D.KZ.δ') (LinearMap.ker (lin D.C1.δ)) = perp D.KZ.ε'

/-- The X-halves of assumptions 1 and 2 (`d'₁` surjective, `d'₁(Ker d₁) = Ker ε'ᵀ_x`), the only
halves that enter the classical case. -/
def AssumptionsX : Prop :=
  Function.Surjective (lin D.KX.d') ∧
    Submodule.map (lin D.KX.d') (LinearMap.ker (lin D.C1.d)) = perp D.KX.ε'

/-- `ε_x(Ker ε'_x)`. -/
def epsXKer : Submodule (ZMod 2) (Q1 →₀ ZMod 2) :=
  Submodule.map (lin D.KX.ε) (LinearMap.ker (lin D.KX.ε'))

/-- `ε_z(Ker ε'_z)`. -/
def epsZKer : Submodule (ZMod 2) (Q1 →₀ ZMod 2) :=
  Submodule.map (lin D.KZ.ε) (LinearMap.ker (lin D.KZ.ε'))

/-- `dim (A1) = dim (Ker ε'ᵀ_x ⊗ A₂/Im δ₂ᵀ) = dim Ker ε'ᵀ_x · (|A₂| − rank δ₂ᵀ)` (p. 30). -/
def dimA1 : ℤ :=
  dimZ (perp D.KX.ε') * ((Fintype.card A2 : ℤ) - dimZ (LinearMap.range (lin D.C2.δT)))

/-- `dim (A2) = dim ((Ker d₁ᵀ ⊗ Q₂)/(ε_x(Ker ε'_x) ⊗ Im δ₂))` (p. 30). -/
def dimA2 : ℤ :=
  dimZ (perp D.C1.d) * (Fintype.card Q2 : ℤ) -
    dimZ D.epsXKer * dimZ (LinearMap.range (lin D.C2.δ))

/-- `dim (A4)`: `Ker ε_x ⊗ A₂` and `Ker ε'_x / Ker ε_x ⊗ Ker δ₂` (p. 31). -/
def dimA4 : ℤ :=
  dimZ (LinearMap.ker (lin D.KX.ε)) * (Fintype.card A2 : ℤ) +
    (dimZ (LinearMap.ker (lin D.KX.ε')) - dimZ (LinearMap.ker (lin D.KX.ε))) *
      dimZ (LinearMap.ker (lin D.C2.δ))

/-- `dim (A5)`: `(Ker d₁ ∩ Ker d'₁) ⊗ Q₂` and `Ker d₁/(Ker d₁ ∩ Ker d'₁) ⊗ Ker δ₂ᵀ` (p. 31). -/
def dimA5 : ℤ :=
  dimZ (LinearMap.ker (lin D.C1.d) ⊓ LinearMap.ker (lin D.KX.d')) * (Fintype.card Q2 : ℤ) +
    (dimZ (LinearMap.ker (lin D.C1.d)) -
        dimZ (LinearMap.ker (lin D.C1.d) ⊓ LinearMap.ker (lin D.KX.d'))) *
      dimZ (LinearMap.ker (lin D.C2.δT))

/-- `dim (A6) = dim (Ker ε'ᵀ_z ⊗ B₂/Im d₂ᵀ)` (p. 31). -/
def dimA6 : ℤ :=
  dimZ (perp D.KZ.ε') * ((Fintype.card B2 : ℤ) - dimZ (LinearMap.range (lin D.C2.dT)))

/-- `dim (A7) = dim ((Ker d₁ᵀ ⊗ Ker d₂ᵀ)/(ε_x(Ker ε'_x) ⊗ Im δ₂ + Im δ₁ ⊗ Ker d₂ᵀ))` (p. 32),
computed with `dim (U ⊗ V + U' ⊗ V') = dim U dim V + dim U' dim V' − dim (U ∩ U') dim V` for
`V ⊆ V'` (here `Im δ₂ ⊆ Ker d₂ᵀ`). -/
def dimA7 : ℤ :=
  dimZ (perp D.C1.d) * dimZ (perp D.C2.d) -
    (dimZ D.epsXKer * dimZ (LinearMap.range (lin D.C2.δ)) +
      dimZ (LinearMap.range (lin D.C1.δ)) * dimZ (perp D.C2.d) -
      dimZ (D.epsXKer ⊓ LinearMap.range (lin D.C1.δ)) * dimZ (LinearMap.range (lin D.C2.δ)))

/-- `dim (A8) = dim (Ker δ₁ᵀ/(ε_z(Ker ε'_z) + Im d₁) ⊗ Im d₂)` (p. 32). -/
def dimA8 : ℤ :=
  (dimZ (perp D.C1.δ) - dimZ (D.epsZKer ⊔ LinearMap.range (lin D.C1.d))) *
    dimZ (LinearMap.range (lin D.C2.d))

/-- `dim (A9)`: `Ker ε_z ⊗ B₂` and `Ker ε'_z/Ker ε_z ⊗ Ker d₂` (p. 32). -/
def dimA9 : ℤ :=
  dimZ (LinearMap.ker (lin D.KZ.ε)) * (Fintype.card B2 : ℤ) +
    (dimZ (LinearMap.ker (lin D.KZ.ε')) - dimZ (LinearMap.ker (lin D.KZ.ε))) *
      dimZ (LinearMap.ker (lin D.C2.d))

/-- `dim (A10)`: `(Ker δ₁ ∩ Ker δ'₁) ⊗ Q₂` and `Ker δ₁/(Ker δ₁ ∩ Ker δ'₁) ⊗ Ker d₂ᵀ` (p. 32). -/
def dimA10 : ℤ :=
  dimZ (LinearMap.ker (lin D.C1.δ) ⊓ LinearMap.ker (lin D.KZ.δ')) * (Fintype.card Q2 : ℤ) +
    (dimZ (LinearMap.ker (lin D.C1.δ)) -
        dimZ (LinearMap.ker (lin D.C1.δ) ⊓ LinearMap.ker (lin D.KZ.δ'))) *
      dimZ (LinearMap.ker (lin D.C2.dT))

/-- `dim (A11) = dim ((ε_x(Ker ε'_x) ∩ Im δ₁) ⊗ Im δ₂)` (p. 32). -/
def dimA11 : ℤ :=
  dimZ (D.epsXKer ⊓ LinearMap.range (lin D.C1.δ)) * dimZ (LinearMap.range (lin D.C2.δ))

/-- `dim (A12) = dim ((ε_z(Ker ε'_z) ∩ Im d₁) ⊗ Im d₂)` (p. 32). -/
def dimA12 : ℤ :=
  dimZ (D.epsZKer ⊓ LinearMap.range (lin D.C1.d)) * dimZ (LinearMap.range (lin D.C2.d))

end CSSCLData

end CoupledLayerCodes

end


