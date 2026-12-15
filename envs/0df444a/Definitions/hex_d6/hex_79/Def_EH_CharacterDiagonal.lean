-- Prove2me | Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal
-- name    : EH_CharacterDiagonal
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:20:30.706663+00:00
-- url     : https://prove2.me/theorems/d679c719-545d-5c8d-89a3-4526a05f0045
-- title:
--   Definitions from CharacterDiagonal: characterDiagonal, diagonalRoot, primitiveEnergy
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `characterDiagonal`, `diagonalRoot`, `primitiveEnergy`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor

open Finset ArithmeticFunction
open scoped Classical

namespace ElliottHalberstam

/-- Energy at primitive modulus d. -/
noncomputable def primitiveEnergy (x : ℝ) (d : ℕ) : ℝ :=
  ∑ χ : DirichletCharacter ℂ d with χ.IsPrimitive, ‖psiChar x χ‖ ^ 2

/-- The diagonal in the squared, unnormalised large-conductor wave. -/
noncomputable def characterDiagonal (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with D < χ.conductor,
      ‖psiChar x χ.primitiveCharacter‖ ^ 2

/-- Normalised square root, in the same units as ELarge. -/
noncomputable def diagonalRoot (x : ℝ) (D q : ℕ) : ℝ :=
  √(characterDiagonal x D q) / (q.totient : ℝ)

end ElliottHalberstam


