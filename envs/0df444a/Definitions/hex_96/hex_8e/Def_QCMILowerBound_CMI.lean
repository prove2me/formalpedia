-- Prove2me | Definitions.hex_96.hex_8e.Def_QCMILowerBound_CMI
-- name    : QCMILowerBound_CMI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:28.250172+00:00
-- url     : https://prove2.me/theorems/968ec540-246c-5732-b525-6842f0769faf
-- title:
--   Conditional mutual information $I(A:C|B)_\rho$ (Eq. (1.2)), in nats
-- statement:
--   For a tripartite state $\rho_{ABC}$,
--   $$I(A:C|B)_\rho=S(\rho_{AB})+S(\rho_{BC})-S(\rho_{ABC})-S(\rho_B),\qquad(1.2)$$
--   where the reduced states are partial traces of $\rho_{ABC}$ and $S(\rho)=-\operatorname{Tr}\rho\log\rho$ (natural logarithm, $0\log 0=0$).
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Eq. (1.2), p. 2

import Mathlib
import Definitions.hex_93.hex_bf.Def_QCMILowerBound_MatrixFunctions
import Definitions.hex_13.hex_b4.Def_QCMILowerBound_Tripartite

noncomputable section

namespace QCMILowerBound

/-!
# Conditional mutual information (Eq. (1.2)), in nats

L. Zhang, J. Wu, arXiv:1403.1424v2, Eq. (1.2), p. 2:
`I(A : C|B)_ρ = S(ρ_AB) + S(ρ_BC) − S(ρ_ABC) − S(ρ_B)`, with `S(ρ) = −Tr(ρ log ρ)` the von Neumann
entropy (natural logarithm, `0 log 0 = 0`).
-/

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Conditional mutual information `I(A : C|B)_ρ` of `ρ = ρ_ABC` on `A × (B × C)`, in nats; all
reduced states are partial traces of `ρ`. -/
def cmi (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  entropy (margAB ρ) + entropy (margBC ρ) - entropy ρ - entropy (margB ρ)

end QCMILowerBound


