-- Prove2me | solution 1 for O3.Stage2RouteD.pairing_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:13:09.809613+00:00
-- url     : https://prove2.me/submissions/662ce088-f607-4eaf-9b40-57df1c586bdc

import Definitions.hex_08.hex_0e.Def_O3_GeometryExperimental
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_17.hex_38.Thm_O3_pairing_comm


set_option autoImplicit true
open scoped BigOperators
open O3 O3.Stage2RouteD
namespace O3.Stage2RouteD
theorem _root_.solution {d : ℕ} (a : ℝ) (x y : Point d) :
    pairing x (a • y) = a * pairing x y := by
  rw [pairing_comm, pairing_smul_left, pairing_comm]
end O3.Stage2RouteD
