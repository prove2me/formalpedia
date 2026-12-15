-- Prove2me | Definitions.hex_d1.hex_96.Def_KL_Moments
-- name    : KL_Moments
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:18:10.982335+00:00
-- url     : https://prove2.me/theorems/d1969db1-9ce0-50cb-93cc-ac3b37b24325
-- title:
--   Definitions from Moments: fourCount
-- statement:
--   Definitions used in the formal proof of Kloosterman sums: `fourCount`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Moments.lean

import Mathlib
import Definitions.hex_7b.hex_36.Def_KL_Basic

open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- `N(q)`: the number of units `x₁, x₂, y₁, y₂` mod `q` with `x₁ + x₂ = y₁ + y₂` and
`x₁⁻¹ + x₂⁻¹ = y₁⁻¹ + y₂⁻¹`. -/
noncomputable def fourCount (q : ℕ) [NeZero q] : ℕ :=
  (univ.filter fun st : ((ZMod q)ˣ × (ZMod q)ˣ) × ((ZMod q)ˣ × (ZMod q)ˣ) ↦
    (st.1.1 : ZMod q) + (st.1.2 : ZMod q) = (st.2.1 : ZMod q) + (st.2.2 : ZMod q) ∧
    ((st.1.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((st.1.2⁻¹ : (ZMod q)ˣ) : ZMod q) =
      ((st.2.1⁻¹ : (ZMod q)ˣ) : ZMod q) + ((st.2.2⁻¹ : (ZMod q)ˣ) : ZMod q)).card

section prime

variable {p : ℕ} [Fact p.Prime]

end prime

end Kloosterman


