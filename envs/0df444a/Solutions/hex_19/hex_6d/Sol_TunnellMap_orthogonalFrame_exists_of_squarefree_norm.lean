-- Prove2me | solution 1 for TunnellMap.orthogonalFrame_exists_of_squarefree_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:58:05.673114+00:00
-- url     : https://prove2.me/submissions/6ae8ca69-ac72-48c8-bb1f-b4025605293c

import Definitions.hex_45.hex_ea.Def_TunnellMap_AffineLattice
import Definitions.hex_33.hex_8f.Def_TunnellMap_OrthogonalFrameExistence
import Theorems.hex_59.hex_44.Thm_TunnellMap_dot_tripleBezout_of_gcd_eq_one
import Theorems.hex_1a.hex_f5.Thm_TunnellMap_tripleGCD_eq_one_of_squarefree_norm
import Theorems.hex_d4.hex_c9.Thm_TunnellMap_orthogonalFrame_exists_of_bezout

set_option autoImplicit true
open TunnellMap
namespace TunnellMap
theorem _root_.solution {p : Triple} {n : ℤ}
    (hn : Squarefree n) (hnorm : dot p p = n) :
    Nonempty (OrthogonalFrame p) := by
  have hgcd := tripleGCD_eq_one_of_squarefree_norm hn hnorm
  exact orthogonalFrame_exists_of_bezout (dot_tripleBezout_of_gcd_eq_one hgcd)
end TunnellMap
