-- Prove2me | Definitions.hex_2c.hex_d1.Def_TFIMPhaseDiagram_Classical_trotterTarget
-- name    : TFIMPhaseDiagram_Classical_trotterTarget
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T14:47:13.193957+00:00
-- url     : https://prove2.me/theorems/2cd1db42-98f6-44e4-8a64-bbb6b33d2a7e
-- title:
--   Trotterized query targets $\operatorname{Tr}(Q_M)$ and Trotter ratios
-- statement:
--   For a symmetric coupling matrix $J$, fields $h,\eta\in\mathbb R^n$ and a Trotter mesh $M$, let
--   $$Q_M=\big(e^{H_z/M}e^{H_x/M}\big)^M,\qquad H_z=\tfrac12\sum_{i,j}J_{ij}Z_iZ_j+\sum_ih_iZ_i,\qquad H_x=\sum_i\eta_iX_i .$$
--   The Trotterized target of a query is defined as follows:
--
--   1. for the partition-function query, $\operatorname{Tr}(Q_M)$;
--   2. for the query $S\subseteq[n]$, $\operatorname{Tr}(X_SQ_M)/\operatorname{Tr}(Q_M)$;
--   3. for a Pauli string $O$, $\operatorname{Tr}(OQ_M)/\operatorname{Tr}(Q_M)$.
--
--   These are the classical (path-integral) quantities that the algorithm of Theorem 11 actually estimates. By Propositions 9 and 10, for a fine enough mesh $M$ they approximate $Z=\operatorname{Tr}e^H$, $\operatorname{Tr}(X_S\rho)$ and $\operatorname{Tr}(O\rho)$.
-- source:
--   Thuy-Duong (June) Vuong, A computational phase diagram for the transverse field Ising model, STOC 2027 submission #739 (October 2026), canonical source.pdf SHA256 02138c3ee0da2e11c9830e41e823dc009b55592cecb60f77602c2a404f2ecfc7, printed pp.9–10 = PDF pp.9–10, proof of Theorem 11 (quantities Tr(X_S Q_M) and Tr(O Q_M)/Tr(Q_M))

import Definitions.hex_a0.hex_42.Def_TFIMPhaseDiagram_Classical_ram

set_option autoImplicit false
noncomputable section

namespace TFIMPhaseDiagram.Classical

/-- The Trotterized (mesh M) counterpart of each query target: the Trotter partition
function, and the Trotter ratios Tr(X_S Q_M)/Tr(Q_M), Tr(O Q_M)/Tr(Q_M). -/
def trotterTarget {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (h η : Fin n → ℝ) (M : ℕ) : Query n → ℂ
  | .partition => Matrix.trace (trotter J h η M)
  | .xSubset S => Matrix.trace (xSubset S * trotter J h η M) / Matrix.trace (trotter J h η M)
  | .pauli P => Matrix.trace (pauliString P * trotter J h η M) / Matrix.trace (trotter J h η M)

end TFIMPhaseDiagram.Classical


