-- Prove2me | solution 3 for TunnellN41.aEquiv_symm_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:22:11.658487+00:00
-- url     : https://prove2.me/submissions/cb01fb05-d740-4d6e-88c2-4d61db6898f5

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
theorem solution {n : ℤ} (Y : TunnellMap.ARep n) :
    ((aEquiv n).symm Y).1 = (Y.1.x, Y.1.y, Y.1.z) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold aEquiv; try unfold symm; first | rfl | simp_all | ring | omega | grind | aesop)
