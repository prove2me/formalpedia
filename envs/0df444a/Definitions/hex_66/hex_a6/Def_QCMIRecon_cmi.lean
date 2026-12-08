-- Prove2me | Definitions.hex_66.hex_a6.Def_QCMIRecon_cmi
-- name    : QCMIRecon_cmi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:29.555194+00:00
-- url     : https://prove2.me/theorems/66a6d51b-1588-516b-9558-c72436f812f6
-- title:
--   Conditional mutual information $I(C:R|B)_\rho$ (Eq. (1))
-- statement:
--   For a tripartite state $\rho_{BCR}$,
--
--   $$
--   I(C:R|B)_\rho:=S(BC)_\rho+S(BR)_\rho-S(BCR)_\rho-S(B)_\rho,\qquad S(X)_\rho=-\operatorname{tr}(\rho_X\log\rho_X),
--   $$
--
--   the von Neumann entropies of the marginals, with base-2 logarithms.
--
--   **Formalization Note** The value is the published `WildeQIT.AFW.qCondMutualInfo` $I(A;B|C)=H(AC)+H(BC)-H(ABC)-H(C)$ on `A × (B × C)`, applied after the relabelling $((b,c),r)\mapsto(c,(r,b))$; it gives $H(CB)+H(RB)-H(CRB)-H(B)$, which is Eq. (1).
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Eq. (1), p. 1

import Mathlib
import Definitions.hex_13.hex_c3.Def_WildeQIT_AFW_qCondMutualInfo

open Matrix

namespace QCMIRecon

/-!
# Conditional mutual information `I(C : R | B)`

arXiv:1411.4921v4, Eq. (1), p. 1: for a tripartite state `ρ_BCR`,
`I(C : R|B)_ρ := S(BC)_ρ + S(BR)_ρ − S(BCR)_ρ − S(B)_ρ`, with `S(X)_ρ = −tr(ρ_X log ρ_X)`.

The published `WildeQIT.AFW.qCondMutualInfo` is `I(A;B|C) = H(AC) + H(BC) − H(ABC) − H(C)` on the
index type `A × (B × C)` with the base-2 von Neumann entropy `QAlgorithms.vnEntropy`. Relabelling
`((b, c), r) ↦ (c, (r, b))` sends `ρ_BCR` on `(B × C) × R` to that layout with `A := C`, `B := R`,
`C := B`, so the value is `H(CB) + H(RB) − H(CRB) − H(B) = I(C : R|B)_ρ`. Logarithms are base 2.
-/

/-- Regrouping `(B × C) × R ≃ C × (R × B)`. -/
def toCRB (B C R : Type) : (B × C) × R ≃ C × (R × B) where
  toFun x := (x.1.2, (x.2, x.1.1))
  invFun y := ((y.2.2, y.1), y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The conditional mutual information `I(C : R|B)_ρ` of `ρ_BCR` (Eq. (1)), in bits. -/
noncomputable def cmi {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) : ℝ :=
  WildeQIT.AFW.qCondMutualInfo (ρ.reindex (toCRB B C R) (toCRB B C R))

end QCMIRecon


