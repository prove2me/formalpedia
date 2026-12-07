-- Prove2me | Definitions.hex_b5.hex_ac.Def_P06B_IndependentAdaptive
-- name    : P06B_IndependentAdaptive
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-06T17:15:34.34513+00:00
-- url     : https://prove2.me/theorems/b5ac4bf9-8582-5ac8-a5be-a1a12cfb62d2
-- title:
--   Adaptive selections for independent raw-restriction gadgets
-- statement:
--   Defines success of an actual selection on the independent gadgets and a two-query-per-block selection rule that reads the common variable first.
-- source:
--   Independent gadget core of the P06-B raw-restriction research note.

import Definitions.hex_fd.hex_c5.Def_P06B_IndependentGadgets

namespace P06BAdaptiveRelease

open P06BFixed

def localGood (q : Selected) (ρ : Assignment) : Prop :=
  residualWidth (rawRestrict q ρ leftClause) ≤ 2 ∧
  residualWidth (rawRestrict q ρ rightClause) ≤ 2

def familyGood {t : ℕ} (q : Fin t → Selected) (ρ : Fin t → Assignment) : Prop :=
  ∀ i, localGood (q i) (ρ i)

/-- Read variable 0, then read one private variable on the unsatisfied side. -/
def firstStrategy (aValue : Bool) : Selected := fun v =>
  v = 0 ∨ (if aValue then v = 4 else v = 1)

def familyStrategy {t : ℕ} (ρ : Fin t → Assignment) : Fin t → Selected :=
  fun i => firstStrategy (ρ i 0)

end P06BAdaptiveRelease


