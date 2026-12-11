-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.trace_algebraMap_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:11.231424+00:00
-- url     : https://prove2.me/submissions/d106bb84-18e1-446d-99c0-3d1f5483634a

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem trace_algebraMap_of_odd' {K F : Type} [Field K] [Field F] [Algebra K F] [CharP K 2]
    (hodd : Odd (Module.finrank K F)) (a : K) :
    Algebra.trace K F (algebraMap K F a) = a := by
  rw [Algebra.trace_algebraMap]
  obtain ⟨k, hk⟩ := hodd
  rw [hk, add_smul, mul_smul, one_smul]
  have : (2 : ℕ) • (k • a) = 0 := by
    rw [two_nsmul]; exact CharTwo.add_self_eq_zero _
  rw [this, zero_add]

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {K F : Type} [Field K] [Field F] [Algebra K F] [CharP K 2]
    (hodd : Odd (Module.finrank K F)) (a : K) :
    Algebra.trace K F (algebraMap K F a) = a :=
  trace_algebraMap_of_odd' hodd a
