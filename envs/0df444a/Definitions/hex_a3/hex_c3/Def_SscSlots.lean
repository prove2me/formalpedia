-- Prove2me | Definitions.hex_a3.hex_c3.Def_SscSlots
-- name    : SscSlots
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:52:52.782964+00:00
-- url     : https://prove2.me/theorems/a3c38162-72ab-50fe-a3f5-95a98d183a2a
-- title:
--   Reversible layout of padded edges into packets and binary slots
-- statement:
--   The coordinatewise layout of Lemma D.3 exchanges a pair's orientation and a copy bit while respecting repeated symbols. The same function recovers the initial labels and copy bits.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

namespace Ssc.D1

/-- At an unequal pair of symbols, exchange its orientation bit with the copy bit.
At an equal pair, the copy bit becomes the slot bit. -/
def slotCoordinate {r : ℕ} (z : (Fin r × Fin r) × Bool) : (Fin r × Fin r) × Bool :=
  let x := z.1.1
  let y := z.1.2
  ((if z.2 then max x y else min x y, if z.2 then min x y else max x y),
    if x = y then z.2 else decide (y < x))

abbrev Labels (a r : ℕ) := Fin a → Fin r × Fin r
abbrev SlotBits (a : ℕ) := Fin a → Bool

/-- The padded copy coordinate has H blocks of 2^a slots per ordered pair of labels.
The output gives a packet key followed by its slot bits. Applying the same map decodes it. -/
def packetSlots {a r H : ℕ} (x : (Fin H × Labels a r) × SlotBits a) :
    (Fin H × Labels a r) × SlotBits a :=
  ((x.1.1, fun i => (slotCoordinate (x.1.2 i,x.2 i)).1),
    fun i => (slotCoordinate (x.1.2 i,x.2 i)).2)

end Ssc.D1


