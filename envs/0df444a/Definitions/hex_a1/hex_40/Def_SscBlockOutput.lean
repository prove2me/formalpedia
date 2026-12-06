-- Prove2me | Definitions.hex_a1.hex_40.Def_SscBlockOutput
-- name    : SscBlockOutput
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:01.330827+00:00
-- url     : https://prove2.me/theorems/a1402902-34f7-582f-a0b6-f6ef2fc3d47b
-- title:
--   Dense output in the original bit order
-- statement:
--   Projection of the recursive dense output array onto the original polynomial coefficients and their precision bits.

import Definitions.hex_15.hex_fe.Def_SscArrayTree
import Definitions.hex_eb.hex_52.Def_SscModulusSearch

namespace Ssc.D1

/-- Decode only the constant inner coordinate of each outer coefficient. Its bits are
written in the original least-significant-first output order. -/
noncomputable def blockOutput (I : Input) (entry : Entry I) {f : Polynomial ℤ}
    (mon : f.Monic) (d k : ℕ) (lengthEq : I.ell=k+1) (low : ∀ v, Vector (ZMod (2^v)) (d+1)) : List Bool :=
  let G : PortNetwork (integralTower f (k+1)) := lengthEq ▸ rootNetwork I entry mon
  let xs := blockTree mon d k low (choosePlacement I.s) 0 G I.prec
  (List.finRange (k+1)).flatMap (fun j => (List.finRange I.prec).map (fun b =>
    (((xs.get j).get 0).val).testBit b.val))

end Ssc.D1


