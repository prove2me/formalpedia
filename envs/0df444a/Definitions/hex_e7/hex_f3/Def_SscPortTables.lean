-- Prove2me | Definitions.hex_e7.hex_f3.Def_SscPortTables
-- name    : SscPortTables
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:29.790622+00:00
-- url     : https://prove2.me/theorems/e7f3e742-44d6-5457-9210-cb15df8442d8
-- title:
--   Packed port matrix and row-table algorithms
-- statement:
--   Compute original matrix entries and divided tile coefficients from the slots, the grouping bit, the sample and the precision, embedding scalar residues in the constant tower coordinates.

import Definitions.hex_f8.hex_82.Def_SscGridEvaluation

namespace Ssc.D1

namespace RingCode

/-- Embed a coefficient by placing it in the two constant coordinates of the dense tower. -/
def towerScalar {p d t : ℕ} (low : Vector (ZMod (2^p)) (d+1)) (x : ZMod (2^p)) :
    Vector (Vector (ZMod (2^p)) (d+1)) (t+1) :=
  constantRow ((residues p).quotient low) t (constantRow (residues p) d x)

end RingCode

namespace TileLayout

variable {X K : Type} [DecidableEq K] {n a r : ℕ} (L : TileLayout K n a r)

/-- Weight for an actual row and column in the packed matrix. -/
def matrixCode (ops : RingCode X) (p : ℕ) (scalar : ZMod (2^p) → X)
    (shift : Grid a) (z : X) (e j : Fin n) : X :=
  if (L.place e).1=(L.place j).1 then
    ops.gridEvaluation p scalar (packetCenter a) shift (displacementIndex (L.place e).2 (L.place j).2) z
  else ops.zero

/-- Compute the common diagonal weight once for a given sample and then the whole row table. -/
def rowCode (ops : RingCode X) (p : ℕ) (scalar : ZMod (2^p) → X) (integer : ℤ → X)
    (shift : Grid a) (z : X) : Fin n → L.Addresses → ℕ → X :=
  let diagonal := ops.gridEvaluation p scalar (packetCenter a) shift (packetCenter a+shift) z
  L.explicitTable ops integer shift p z diagonal

end TileLayout
end Ssc.D1


