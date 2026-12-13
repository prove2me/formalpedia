-- Prove2me | Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion
-- name    : EH_CharacterExpansion
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:57:29.498477+00:00
-- url     : https://prove2.me/theorems/7c7d218a-ee94-5e44-9d8e-cc1eb862a9a1
-- title:
--   The twisted Chebyshev function ψ(x, χ)
-- statement:
--   For real $x$ and a Dirichlet character $\chi$ modulo $q$ defines
--   $$\psi(x, \chi) = \sum_{1 \le n \le x}\Lambda(n)\chi(n)$$
--   (`psiChar`), where $\Lambda$ is the von Mangoldt function.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/CharacterExpansion.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters

open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- The twisted Chebyshev function `ψ(x, χ) = ∑_{n ≤ x} Λ(n) χ(n)`. -/
noncomputable def psiChar (x : ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioc (0 : ℕ) ⌊x⌋₊, (Λ n : ℂ) * χ (n : ZMod q)

end ElliottHalberstam


