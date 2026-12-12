-- Prove2me | solution 1 for NonAbelianSidonDichotomy.a4_s4_spsidon_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:11:41.299452+00:00
-- url     : https://prove2.me/submissions/d009d749-9a02-4fd0-b068-55cc6c5f788a

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution :
    (∀ i : Fin 3, isPerm4 (a4Wit i) = true ∧ isEvenPerm4 (a4Wit i) = true) ∧
    (∀ i j k l : Fin 3, p4Eq (p4Comp (a4Wit i) (a4Wit j)) (p4Comp (a4Wit k) (a4Wit l)) = true →
      i = k ∧ j = l) ∧
    (∀ i : Fin 4, isPerm4 (s4Wit i) = true) ∧
    (∀ i j k l : Fin 4, p4Eq (p4Comp (s4Wit i) (s4Wit j)) (p4Comp (s4Wit k) (s4Wit l)) = true →
      i = k ∧ j = l) := by
  decide +kernel
