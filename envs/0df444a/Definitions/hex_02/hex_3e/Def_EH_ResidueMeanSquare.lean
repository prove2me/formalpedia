-- Prove2me | Definitions.hex_02.hex_3e.Def_EH_ResidueMeanSquare
-- name    : EH_ResidueMeanSquare
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:20:58.055668+00:00
-- url     : https://prove2.me/theorems/023e95a4-e021-55fd-a00c-6fa22c750dcc
-- title:
--   Definitions from ResidueMeanSquare: exceptionalResidues, residueRMS, trimmedError
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `exceptionalResidues`, `residueRMS`, `trimmedError`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ResidueMeanSquare.lean

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Root mean square of the original discrepancy over the φ(q) reduced classes. -/
noncomputable def residueRMS (x : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    √((∑ a : (ZMod q)ˣ, (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2) /
      (q.totient : ℝ))

/-- Reduced residues whose error exceeds (log x)^B times the RMS. -/
noncomputable def exceptionalResidues (x B : ℝ) (q : ℕ) [NeZero q] : Finset (ZMod q)ˣ :=
  univ.filter fun a ↦ Real.log x ^ B * residueRMS x q <
    |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

/-- Maximum error after zeroing the exceptional reduced residues. -/
noncomputable def trimmedError (x B : ℝ) (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, if a ∈ exceptionalResidues x B q then (0 : ℝ)
      else |psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)|

end ElliottHalberstam


