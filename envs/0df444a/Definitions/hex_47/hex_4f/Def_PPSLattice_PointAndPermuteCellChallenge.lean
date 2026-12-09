-- Prove2me | Definitions.hex_47.hex_4f.Def_PPSLattice_PointAndPermuteCellChallenge
-- name    : PPSLattice_PointAndPermuteCellChallenge
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T01:39:06.284466+00:00
-- url     : https://prove2.me/theorems/474f366d-517b-53fd-8a0d-5ec6f08ae90e
-- title:
--   Cell hybrids for point-and-permute challenge garbling
-- statement:
--   The challenge garbler replaces unreachable rows before a specified cut by independent uniform words. Its other rows, public topology, input labels, and output decoding masks have the concrete scheme’s usual format. The cut orders cells by gate and point-and-permute row.
-- source:
--   WW24, Definition 4.1 and Theorem 4.2, point-and-permute construction, https://opencryptology.org/2024/1486/versions/20260428T172000Z.pdf#page=12. Mission theorem https://prove2.me/theorems/2bc496c7-4311-5ed6-8c51-03f4475517d8.

import Definitions.hex_42.hex_0d.Def_PPSLattice_PointAndPermuteGarb

set_option autoImplicit false
set_option maxHeartbeats 4800000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

/-- The row index in wire-colour order. -/
def rowNumber (r : Row) : ℕ := 2*r.1.toNat+r.2.toNat

def cellNumber (i : ℕ) (r : Row) : ℕ := 4*i+rowNumber r

/-- The partially redacted transcript still carries the original real active
label at every wire. The cut is the number of cells already considered. -/
noncomputable def hybridTraceTables {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (cut : ℕ) : ℕ → Str → List FixedTopology.Gate → PMF (List (Table (n+1)))
  | _,_,[] => PMF.pure []
  | number,clear,g::gs =>
    let L := K g.left
    let R := K g.right
    let left := wireLabel L (clear.getD g.left false)
    let right := wireLabel R (clear.getD g.right false)
    let res := fun (Rand : Table (n+1)) r =>
      if cellNumber number r < cut ∧ r ≠ row left right then Rand r else
        realTable F nonce number L R (K clear.length) g.table r
    (PMF.uniformOfFintype (Table (n+1))).bind fun Rand =>
      (hybridTraceTables F nonce K cut (number+1) (FixedTopology.step clear g) gs).map
        (fun tail => res Rand :: tail)

/-- In the exact Garb game, substitute this law for the challenge ciphertext
only. The auxiliary circuit query laws keep their original real semantics. -/
noncomputable def cellChallenge (F : PRFFamily) (n s ell : ℕ) (raw x : Str)
    (C : RestrictedDec.Circuit) (cut : ℕ) : PMF Str :=
  let c := FixedTopology.compile ell s C
  (AvgPHETH.uniformDist n).bind fun nonce =>
    (AvgPHETH.uniformDist ((2*n+1)*c.1.length)).bind fun tape =>
      let K := fullKey n ell raw tape
      (hybridTraceTables (F n) nonce K cut 0 x c.1).map
        (fun tables => nonce ++ tables.flatMap tableWord ++ realOutputMasks K c.2)

end PPSLattice.GarbRows


