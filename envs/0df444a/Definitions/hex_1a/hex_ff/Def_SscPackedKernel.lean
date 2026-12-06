-- Prove2me | Definitions.hex_1a.hex_ff.Def_SscPackedKernel
-- name    : SscPackedKernel
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:31.613163+00:00
-- url     : https://prove2.me/theorems/1afff534-9839-5924-978f-48cd6128a738
-- title:
--   Indexed port positions on the centered Cauchy grid
-- statement:
--   An injective placement into packets and binary slots determines the centered displacement for every pair of real ports, including zero entries between packets.

import Definitions.hex_30.hex_2c.Def_SscCrossing
import Definitions.hex_0e.hex_7a.Def_SscPlacement

namespace Ssc.D1

def packetCenter (a : ℕ) : Grid a := ((2^a:ℕ):Grid a)

/-- The displacement y-x is represented on the full centered grid. -/
def displacementIndex {a : ℕ} (x y : Fin (2^a)) : Grid a := ((2^a+y.val-x.val:ℕ):Grid a)

/-- Across different packets the entry is zero. Ports of a single wire occupy the same slot. -/
def packedPort {n a : ℕ} {K : Type} [DecidableEq K] (place : Fin n → K × Fin (2^a)) (i j : Fin n) : Option (Grid a) :=
  if (place i).1=(place j).1 then some (displacementIndex (place i).2 (place j).2) else none

end Ssc.D1


