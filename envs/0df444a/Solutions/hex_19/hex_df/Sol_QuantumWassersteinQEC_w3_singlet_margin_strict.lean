-- Prove2me | solution 1 for QuantumWassersteinQEC.w3_singlet_margin_strict
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:50:48.712877+00:00
-- url     : https://prove2.me/submissions/bb2732ff-c490-43a5-bf3b-a909681c9d04

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    let low : QuadInt 33 := ⟨-11, 3⟩
    let high : QuadInt 33 := ⟨33, -3⟩
    QuadInt.isPos low ∧ QuadInt.isPos high := by
  constructor
  · exact Or.inr (Or.inr (Or.inr ⟨by decide, by decide, by decide⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))
