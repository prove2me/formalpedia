-- Prove2me | Definitions.hex_40.hex_a3.Def_EH_LargeConductor
-- name    : EH_LargeConductor
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:20:00.438067+00:00
-- url     : https://prove2.me/theorems/40a3c860-ad37-528a-9fd3-e9689d5175c7
-- title:
--   Definitions from LargeConductor: ELarge, LargeConductorBound, LargeConductorTail, largeConductorWave, smallConductorMass, smallConductorWave
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `ELarge`, `LargeConductorBound`, `LargeConductorTail`, `largeConductorWave`, `smallConductorMass`, `smallConductorWave`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/LargeConductor.lean

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Definitions.hex_3e.hex_d4.Def_EH_PrimitiveCancellation

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Part of the primitive wave with conductor strictly greater than D. -/
noncomputable def largeConductorWave (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with D < χ.conductor,
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- The dropped terms, with the boundary conductor D included. -/
noncomputable def smallConductorWave (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q]
    (a : (ZMod q)ˣ) : ℂ :=
  ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q) with χ.conductor ≤ D,
    (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter

/-- Maximum over all reduced residues, retaining the complex sum inside the norm. -/
noncomputable def ELarge (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, ‖largeConductorWave x D a‖ / (q.totient : ℝ)

/-- Absolute majorant for the discarded part after grouping by conductor. -/
noncomputable def smallConductorMass (x : ℝ) (D q : ℕ) : ℝ :=
  (q.totient : ℝ)⁻¹ * ∑ d ∈ q.divisors with 2 ≤ d,
    if d ≤ D then primSum ⌊x⌋₊ d else 0

/-- A single log-saving target with the small conductors removed. -/
def LargeConductorBound (θ A B : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Icc 1 ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q ≤ C * x / Real.log x ^ A

/-- Restrict the large-conductor estimate to the moduli x^σ < q ≤ x^θ. -/
def LargeConductorTail (σ θ A B : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊, ELarge x ⌊Real.log x ^ B⌋₊ q ≤
      C * x / Real.log x ^ A

end ElliottHalberstam


