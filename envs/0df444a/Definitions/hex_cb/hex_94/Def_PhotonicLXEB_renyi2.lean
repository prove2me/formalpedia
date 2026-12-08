-- Prove2me | Definitions.hex_cb.hex_94.Def_PhotonicLXEB_renyi2
-- name    : PhotonicLXEB_renyi2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:12.852661+00:00
-- url     : https://prove2.me/theorems/cb94ac8d-c870-5d77-892e-49857153c030
-- title:
--   Rényi-2 entropy $S_2(\rho)=-\log\operatorname{Tr}\rho^2$
-- statement:
--   $S_2(\rho)=-\log\operatorname{Tr}[\rho^2]$ with the natural logarithm (Eq. (E46)); `renyi2` takes the real part of the trace (real for Hermitian $\rho$).
-- source:
--   arXiv:2604.15258v2, Eq. (E46), p. 53

import Mathlib

namespace PhotonicLXEB

/-!
# The Rényi-2 entropy `S_2(ρ) = −log Tr[ρ²]`

Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2, Appendix E 3, Eq. (E46), p. 53:
`S_2(ρ_q) = −log Tr[ρ_q²]`, natural logarithm (Eq. (E52) uses the natural-log binary entropy). For a
density operator `Tr[ρ²] ∈ (0, 1]` is real; `renyi2` takes the real part of the trace.
-/

/-- The Rényi-2 entropy `S_2(ρ) = −log Tr[ρ²]` (Eq. (E46)), natural logarithm. -/
noncomputable def renyi2 {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : ℝ :=
  -Real.log (ρ * ρ).trace.re

end PhotonicLXEB


