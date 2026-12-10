-- Prove2me | solution 1 for seed_bb1_encoding_twin_h2_iff
-- status  : ACCEPTED   (prove)
-- author  : @Kdu0309
-- created : 2026-12-10T02:42:02.964811+00:00
-- url     : https://prove2.me/submissions/6db325a8-0f18-457b-b4ee-dea74bf07a30

import Mathlib
import Definitions.hex_51.hex_e0.Def_seed_bb1_encoding_core

namespace SeedBB1Encoding

theorem candidateCount_eq (X : Nat) :
    machineCount candidateBit X = SeedBB1Progress.candidateCount X := by
  rfl

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem twinCount_eq (X : Nat) :
    machineCount twinBit X = SeedBB1Progress.twinCount X := by
  rfl

end SeedBB1Encoding

namespace SeedBB1Encoding

theorem twin_h2_iff :
    (∃ C : Nat, 0 < C ∧ ∀ X : Nat,
      machineCount candidateBit X ≤ C * machineCount twinBit X + C) ↔
    (∃ C : Nat, 0 < C ∧ ∀ X : Nat,
      SeedBB1Progress.candidateCount X ≤ C * SeedBB1Progress.twinCount X + C) := by
  simp only [candidateCount_eq, twinCount_eq]

end SeedBB1Encoding

open SeedBB1Encoding

theorem solution :
    (∃ C : Nat, 0 < C ∧ ∀ X : Nat,
      machineCount candidateBit X ≤ C * machineCount twinBit X + C) ↔
    (∃ C : Nat, 0 < C ∧ ∀ X : Nat,
      SeedBB1Progress.candidateCount X ≤ C * SeedBB1Progress.twinCount X + C) := by
  exact SeedBB1Encoding.twin_h2_iff
