-- Prove2me | Definitions.hex_51.hex_10.Def_PurifMetrology_Cf
-- name    : PurifMetrology_Cf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:52.450474+00:00
-- url     : https://prove2.me/theorems/511087fc-fb44-5669-a2db-387199aa5e25
-- title:
--   Eq. (2) — the QCRB value $C_F(\rho_\theta, W) = \mathrm{Tr}(W J(\rho_\theta)^{-1})$
-- statement:
--   The QCRB value of a parameterized family ρ at x with real cost matrix W is C_F(ρ_x, W) := Tr(W J(ρ_x)⁻¹), J the SLD QFIM of Eq. (F2).
--
--   **Formalization Note** Lean's matrix inverse is 0 on a singular matrix; every statement that uses C_F assumes J(ρ_θ) ≻ 0 (Appendix A (6)).
-- source:
--   arXiv:2605.03975v3, Eq. (2), p. 2

import Mathlib
import Definitions.hex_37.hex_22.Def_PurifMetrology_qfim

/-!
# The QCRB value `C_F(ρ_θ, W)`

Sisi Zhou, *Quantum metrology of mixed states via purification*, arXiv:2605.03975v3, Eq. (2) and
the line after it, p. 2: `Tr(WV) ≥ Tr(W J(ρ_θ)⁻¹) =: C_F(ρ_θ, W)`.
-/

namespace PurifMetrology

open Matrix

variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The QCRB value `C_F(ρ_x, W) := Tr(W J(ρ_x)⁻¹)` (p. 2). -/
noncomputable def Cf (ρ : EuclideanSpace ℝ ι → Matrix n n ℂ) (x : EuclideanSpace ℝ ι)
    (W : Matrix ι ι ℝ) : ℝ :=
  (W * (qfim ρ x)⁻¹).trace

end PurifMetrology


