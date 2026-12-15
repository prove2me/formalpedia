-- Prove2me | Definitions.hex_d4.hex_7c.Def_EH_CharacterOffDiagonal
-- name    : EH_CharacterOffDiagonal
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:21:05.297031+00:00
-- url     : https://prove2.me/theorems/d47c0902-afd7-57ed-a46c-7a7b975c1a77
-- title:
--   Definitions from CharacterOffDiagonal: EOff, OffDiagonalTail, characterCross, crossTerms
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `EOff`, `OffDiagonalTail`, `characterCross`, `crossTerms`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterOffDiagonal.lean

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Ordered pairs of distinct indices. The real part is taken after summation. -/
noncomputable def crossTerms {ι : Type*} (S : Finset ι) (f : ι → ℂ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S.erase i, f i * (starRingEnd ℂ) (f j)).re

/-- The signed correlation of different characters at one reduced residue. -/
noncomputable def characterCross (x : ℝ) (D : ℕ) {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) : ℝ :=
  crossTerms ((univ.erase (1 : DirichletCharacter ℂ q)).filter (fun χ ↦ D < χ.conductor))
    (fun χ ↦ (starRingEnd ℂ) (χ a) * psiChar x χ.primitiveCharacter)

/-- Maximum square root of the positive part of the signed off-diagonal.
Taking absolute values of individual pairs would destroy cancellation. -/
noncomputable def EOff (x : ℝ) (D q : ℕ) : ℝ :=
  if h : q = 0 then 0 else
    letI : NeZero q := ⟨h⟩
    ⨆ a : (ZMod q)ˣ, √(max 0 (characterCross x D a)) / (q.totient : ℝ)

/-- Only the off-diagonal on the remaining moduli, with prescribed exponent 2A+7. -/
def OffDiagonalTail (σ θ A : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x →
    ∑ q ∈ Ioc ⌊x ^ σ⌋₊ ⌊x ^ θ⌋₊, EOff x ⌊Real.log x ^ (A + A + 7)⌋₊ q ≤
      C * x / Real.log x ^ A

end ElliottHalberstam


