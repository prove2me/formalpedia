-- Prove2me | Definitions.hex_79.hex_68.Def_SscTiles
-- name    : SscTiles
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:52.056383+00:00
-- url     : https://prove2.me/theorems/7968bcf4-e939-5007-9836-5e862e7b45cd
-- title:
--   Tile addresses, source moments and port weights
-- statement:
--   Addresses on a packed grid classify the real columns of each packet by their slot residue. A tile determines the source and destination symbols of its crossing modes. Its moments sum only over real columns.

import Definitions.hex_1a.hex_ff.Def_SscPackedKernel
import Definitions.hex_c6.hex_f2.Def_SscGroupAssignments
import Definitions.hex_86.hex_3d.Def_SscSampleValue

namespace Ssc.D1

abbrev Tile (K : Type) (i : ℕ) := K × Fin (2^(i+1))

def tileAt {K : Type} {n a : ℕ} (place : Fin n → K × Fin (2^a)) (i : ℕ) (j : Fin n) : Tile K i :=
  ((place j).1,⟨(place j).2.val % 2^(i+1),Nat.mod_lt _ (Nat.two_pow_pos _)⟩)

/-- The destination uses the row symbol for this orientation, the source the column symbol. -/
def tileGroups {K : Type} {r i : ℕ} (symbols : K → Fin r × Fin r) (t : Tile K i) : Fin r × Fin r :=
  let s := symbols t.1
  if t.2.val.testBit i then (max s.1 s.2,min s.1 s.2) else (min s.1 s.2,max s.1 s.2)

def tileEdges {K : Type} [DecidableEq K] {n a : ℕ} (place : Fin n → K × Fin (2^a))
    (i : ℕ) (t : Tile K i) : Finset (Fin n) := Finset.univ.filter (fun j => tileAt place i j=t)

def tileMoment {R K : Type} [Semiring R] [DecidableEq K] {n a : ℕ}
    (place : Fin n → K × Fin (2^a)) (i : ℕ) (t : Tile K i) (b : ℕ) (X : Fin n → R) : R :=
  (tileEdges place i t).sum (fun j => (((place j).2.val/2^(i+1):ℕ):R)^b*X j)

noncomputable def portWeight {R K : Type} [CommRing R] [DecidableEq K] {n a : ℕ}
    (hom : dyadicIntegers →+* R) (place : Fin n → K × Fin (2^a)) (shift : Grid a) (z : R) (e j : Fin n) : R :=
  (integralPortShift (packetCenter a) shift (packedPort place e j)).eval₂ hom z

end Ssc.D1


