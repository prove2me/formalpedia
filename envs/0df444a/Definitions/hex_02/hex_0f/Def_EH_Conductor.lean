-- Prove2me | Definitions.hex_02.hex_0f.Def_EH_Conductor
-- name    : EH_Conductor
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:03:45.276731+00:00
-- url     : https://prove2.me/theorems/020f80d5-0cbf-55f8-b784-c44b90a02379
-- title:
--   Characters with their level, and the primitive character
-- statement:
--   Defines `CharPair`, a Dirichlet character together with its modulus, and for a character $\chi$ modulo $q$ the pair $(f, \chi^*)$ of its conductor $f$ and the primitive character $\chi^*$ modulo $f$ that induces $\chi$ (`primitivePair`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Conductor.lean

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion

open Finset

namespace ElliottHalberstam

/-- A character together with its level, as a dependent pair. -/
abbrev CharPair := Σ d : ℕ, DirichletCharacter ℂ d

/-- The conductor of `χ` and the primitive character inducing `χ`. -/
noncomputable def primitivePair {q : ℕ} (χ : DirichletCharacter ℂ q) : CharPair :=
  ⟨χ.conductor, χ.primitiveCharacter⟩

end ElliottHalberstam


