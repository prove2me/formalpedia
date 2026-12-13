-- Prove2me | Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
-- name    : EH_SiegelTheorem
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:28:00.393186+00:00
-- url     : https://prove2.me/theorems/7dd5f438-a88e-59dd-860d-2a2ced7f3c33
-- title:
--   The product of two characters
-- statement:
--   For Dirichlet characters $\chi_1$ modulo $q_1$ and $\chi_2$ modulo $q_2$ defines their product $\chi_1\chi_2$ as a character modulo $q_1q_2$ (`charProd`), each factor lifted to modulus $q_1q_2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean

import Mathlib
import Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

/-- The character `χ₁ χ₂` modulo `q₁ q₂`. -/
noncomputable def charProd {q1 q2 : ℕ} (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) : DirichletCharacter ℂ (q1 * q2) :=
  changeLevel (Dvd.intro q2 rfl) χ1 * changeLevel (Dvd.intro_left q1 rfl) χ2

end ElliottHalberstam


