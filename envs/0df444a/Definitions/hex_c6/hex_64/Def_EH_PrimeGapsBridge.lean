-- Prove2me | Definitions.hex_c6.hex_64.Def_EH_PrimeGapsBridge
-- name    : EH_PrimeGapsBridge
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:19:25.365954+00:00
-- url     : https://prove2.me/theorems/c6640770-94c0-5e85-963e-f8f4bb4171dc
-- title:
--   Definitions from PrimeGapsBridge: BombieriVinogradov, primeCountingZMod, pi
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `BombieriVinogradov`, `primeCountingZMod`, `pi`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimeGapsBridge.lean

import Mathlib
import Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Real

namespace PrimeGapsChallenge

noncomputable def Real.primeCountingZMod (x : ℝ) (q : ℕ) (a : ZMod q) : ℕ :=
  {p : ℕ | p.Prime ∧ (p : ZMod q) = a ∧ p ≤ x}.ncard

-- from PNT+
noncomputable def pi (x : ℝ) : ℝ :=
  ⌊x⌋₊.primeCounting

local notation "π(" x "; " q ", " a ")" => Real.primeCountingZMod x q a
local notation "π(" x ")" => pi x

open Nat in
-- Corresponds to (1.3) in James Maynard's paper *Small gaps between primes*.
def BombieriVinogradov : Prop := ∀ θ < (1 / 2 : ℝ), ∀ A ≥ (1 : ℝ), ∃ c > (0 : ℝ), ∀ x ≥ (3 : ℝ),
    ∑ q ∈ Icc (1 : ℕ) ⌊x ^ θ⌋₊, ⨆ a : (ZMod q)ˣ, |(π(x; q, a) - π(x) / φ q : ℝ)| ≤ c * x / x.log ^ A

end PrimeGapsChallenge

namespace ElliottHalberstam

end ElliottHalberstam


