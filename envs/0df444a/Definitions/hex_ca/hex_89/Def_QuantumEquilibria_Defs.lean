-- Prove2me | Definitions.hex_ca.hex_89.Def_QuantumEquilibria_Defs
-- name    : QuantumEquilibria_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-16T17:39:51.243666+00:00
-- url     : https://prove2.me/theorems/ca89feb2-8fe2-5f08-ad79-8e33dfcdfcea
-- title:
--   Equilibrium of a projection operator
-- statement:
--   Defines Equilibrium P v := P v = v: a vector unchanged by the process P (a fixed point / eigenvector of eigenvalue 1). For an orthogonal projection these are exactly the vectors in its range. The setting is a real inner product space; the measurement is an orthogonal projection (Mathlib IsStarProjection).
-- source:
--   https://assumptionsofphysics.org/problems/009-QuantumStatesAsEquilibria

import Mathlib

namespace QuantumEquilibria

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An equilibrium of a process P is a vector unchanged by it (a fixed point / eigenvector
of eigenvalue 1). For an orthogonal projection these are exactly the vectors in its range. -/
def Equilibrium (P : H →L[ℝ] H) (v : H) : Prop := P v = v

end QuantumEquilibria


