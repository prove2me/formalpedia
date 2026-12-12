-- Prove2me | solution 2 for NonAbelianSidonDichotomy.a4_s4_spsidon_certified
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:04:05.074881+00:00
-- url     : https://prove2.me/submissions/4dff6984-c3f9-4c61-95ff-a3e3edfa9b60

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution :
    (∀ i : Fin 3, isPerm4 (a4Wit i) = true ∧ isEvenPerm4 (a4Wit i) = true) ∧
    (∀ i j k l : Fin 3, p4Eq (p4Comp (a4Wit i) (a4Wit j)) (p4Comp (a4Wit k) (a4Wit l)) = true →
      i = k ∧ j = l) ∧
    (∀ i : Fin 4, isPerm4 (s4Wit i) = true) ∧
    (∀ i j k l : Fin 4, p4Eq (p4Comp (s4Wit i) (s4Wit j)) (p4Comp (s4Wit k) (s4Wit l)) = true →
      i = k ∧ j = l) := by
  decide
