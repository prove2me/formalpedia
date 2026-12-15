-- Prove2me | Definitions.hex_91.hex_25.Def_AR_Rounding
-- name    : AR_Rounding
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:23:24.80362+00:00
-- url     : https://prove2.me/theorems/91258db7-40d7-5f8c-9ef4-e68e3d8ae807
-- title:
--   Definitions from Rounding: augCol, augMatrix, augRank, bound
-- statement:
--   Definitions used in the formal proof of Augmented rank criterion: `augCol`, `augMatrix`, `augRank`, `bound`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/AugmentedRank/AugmentedRank/Rounding.lean

import Mathlib
import Definitions.hex_e6.hex_43.Def_AR_Basic

open Finset

namespace AugmentedRank

variable {n : ℕ}

/-- The column `(aⱼ mod 2, 1) ∈ 𝔽₂^{n+1}` of a square-free generator with support `e`; the extra
coordinate `none` is the appended row of ones. -/
def augCol (e : Finset (Fin n)) : Option (Fin n) → ZMod 2
  | none => 1
  | some i => if i ∈ e then 1 else 0

variable (E : Finset (Finset (Fin n)))

/-- The augmented matrix `Ã`: the exponent matrix of the generators reduced mod 2, with a row of
ones appended (rows indexed by `Option (Fin n)`, the extra row being `none`). -/
def augMatrix : Matrix (Option (Fin n)) E (ZMod 2) := fun r e => augCol e.1 r

/-- `r(I) = rank_{𝔽₂} Ã`. -/
noncomputable def augRank : ℕ := (augMatrix E).rank

/-- `N(I) = ⌈r(I)/2⌉`. -/
noncomputable def bound : ℕ := (augRank E + 1) / 2

variable {E}

end AugmentedRank


