-- Prove2me | solution 1 for CommutatorMagic.clifford_haar_mixing_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:37:49.970122+00:00
-- url     : https://prove2.me/submissions/19597394-bffe-4e26-8ae7-ff7e81aeba43

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (p q : Int) :
    (135 * (2 * q - p) ≤ 144 * q ↔ 15 * p ≥ 14 * q) ∧
    (81 * (5 * q - 3 * p) ≤ 180 * q ↔ 27 * p ≥ 25 * q) :=
  ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
