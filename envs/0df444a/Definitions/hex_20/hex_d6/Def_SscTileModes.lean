-- Prove2me | Definitions.hex_20.hex_d6.Def_SscTileModes
-- name    : SscTileModes
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:10.290012+00:00
-- url     : https://prove2.me/theorems/20d633d1-6c35-5c0f-a903-8f8f4ac75a71
-- title:
--   Grouping the finite tile modes by destination and source
-- statement:
--   Bijections relate the tile-and-exponent addresses to the grouped mode indices. Bits of a local column assignment furnish the source moments in the coefficient ring.

import Definitions.hex_79.hex_68.Def_SscTiles
import Definitions.hex_c5.hex_25.Def_SscModes

namespace Ssc.D1

abbrev TargetFiber {Z : Type} {r : ℕ} (ends : Z → Fin r × Fin r) (g : Fin r) := {z : Z // (ends z).1=g}

abbrev ModeFiber {Z : Type} {r : ℕ} (ends : Z → Fin r × Fin r) (g h : Fin r) :=
  {z : TargetFiber ends g // (ends z.val).2=h}

def modeCounts {Z : Type} [Fintype Z] {r : ℕ} (ends : Z → Fin r × Fin r) (g h : Fin r) : ℕ :=
  Fintype.card (ModeFiber ends g h)

noncomputable def incomingAt {Z : Type} [Fintype Z] {r : ℕ} (ends : Z → Fin r × Fin r) (g : Fin r) :
    Incoming (modeCounts ends) g ≃ TargetFiber ends g :=
  (Equiv.sigmaCongrRight (fun h => (Fintype.equivFin (ModeFiber ends g h)).symm)).trans
    (Equiv.sigmaFiberEquiv (fun z : TargetFiber ends g => (ends z.val).2))

/-- Every tile and exponent has exactly one mode address, including empty tiles. -/
noncomputable def modeAddress {Z : Type} [Fintype Z] {r : ℕ} (ends : Z → Fin r × Fin r) :
    (Σ g, Incoming (modeCounts ends) g) ≃ Z :=
  (Equiv.sigmaCongrRight (incomingAt ends)).trans (Equiv.sigmaFiberEquiv (fun z => (ends z).1))

/-- Interpret the column bits of a stored group assignment in the coefficient ring. -/
def columnValue {R : Type} [Zero R] [One R] {n r : ℕ} (rows cols : Fin n → Fin r) (g : Fin r)
    (code : Fin (localSize rows cols g)) (j : Fin n) : R :=
  if localBits cols g (groupBits rows cols g code).2 j then 1 else 0

end Ssc.D1


