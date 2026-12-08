-- Prove2me | Definitions.hex_69.hex_0f.Def_ZhangCMISelfComm_CMI
-- name    : ZhangCMISelfComm_CMI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:59.992479+00:00
-- url     : https://prove2.me/theorems/690fa819-338a-5ccf-895d-3c981c1c300e
-- title:
--   Conditional mutual information $I(A:C|B)_\rho$ (Eq. (1.2)), in bits
-- statement:
--   For a tripartite state $\rho_{ABC}$,
--   $$I(A:C|B)_\rho=S(\rho_{AB})+S(\rho_{BC})-S(\rho_{ABC})-S(\rho_B),\qquad(1.2)$$
--   where the reduced states are partial traces of $\rho_{ABC}$ and $S(\rho)=-\operatorname{Tr}\rho\log_2\rho$ (with $0\log 0=0$) is the von Neumann entropy in bits.
--
--   **Formalization Note** $S$ is the published `QAlgorithms.vnEntropy` (base 2). The paper does not fix the base; base 2 is the one in which the Section 3 constants $1/(2\ln 2)$ and $1/(8\ln 2)$ are Pinsker's constant.
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Eq. (1.2), p. 2

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_12.hex_7e.Def_ZhangCMISelfComm_Tripartite

noncomputable section

namespace ZhangCMISelfComm

/-!
# Conditional mutual information (Eq. (1.2))

L. Zhang, arXiv:1212.5023v2, Eq. (1.2), p. 2:
`I(A : C|B)_ρ = S(ρ_AB) + S(ρ_BC) − S(ρ_ABC) − S(ρ_B)`.
`S` is the published `QAlgorithms.vnEntropy`: `S(ρ) = −Tr(ρ log₂ ρ)` (bits, `0 log 0 = 0`).
-/

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Conditional mutual information `I(A : C|B)_ρ` of `ρ = ρ_ABC` on `A × (B × C)`, in bits; all
reduced states are partial traces of `ρ`. -/
def cmi (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  QAlgorithms.vnEntropy (margAB ρ) + QAlgorithms.vnEntropy (margBC ρ) -
    QAlgorithms.vnEntropy ρ - QAlgorithms.vnEntropy (margB ρ)

end ZhangCMISelfComm


