-- Prove2me | solution 1 for YM245Core.d4_combinatorial_bochner_weitzenbock_explicit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:58:55.429982+00:00
-- url     : https://prove2.me/submissions/ffbc58de-1c5e-45f2-9a0b-cfe7c15042e7

import Definitions.hex_58.hex_cf.Def_Core_8APBST

open YM245Core

theorem solution :
    unorderedPosPairs.length = 66 ∧
    (filterL (fun p => intEq (dot4 p.1 p.2) (-1)) unorderedPosPairs).length = 16 ∧
    (filterL (fun p => intEq (dot4 p.1 p.2) 1) unorderedPosPairs).length = 32 ∧
    (filterL (fun p => intEq (dot4 p.1 p.2) 0) unorderedPosPairs).length = 18 ∧
    allL (fun p => Nat.beq (countApexes p.1 p.2) 4)
      (filterL (fun p => intEq (dot4 p.1 p.2) 0) unorderedPosPairs) = true ∧
    48 * 2 = 32 * 3 ∧
    18 * 16 = 32 * 9 ∧
    2 * 3 + 9 = 15 ∧
    3 * 15 = 5 * 9 ∧
    2 * (16 * 4 + 6 * 8) = 224 ∧
    (4 + 6) * 4 = 40 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
