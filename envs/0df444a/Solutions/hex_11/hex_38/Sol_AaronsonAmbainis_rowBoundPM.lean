-- Prove2me | solution 1 for AaronsonAmbainis.rowBoundPM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:39:08.544061+00:00
-- url     : https://prove2.me/submissions/2bfca2d0-da86-45ef-8986-dbf8c1573801

import Definitions.hex_27.hex_99.Def_AaronsonAmbainis_DetTheorem
import Definitions.hex_e8.hex_c3.Def_AaronsonAmbainis_TwoSided_Main
import Definitions.hex_c4.hex_9c.Def_AaronsonAmbainis_Level_Main
import Definitions.hex_50.hex_8d.Def_AaronsonAmbainis_Average_Main
import Definitions.hex_33.hex_3d.Def_AaronsonAmbainis_Row_Main
import Definitions.hex_87.hex_63.Def_AaronsonAmbainis_Row_DisjointBlocks
import Definitions.hex_d9.hex_a5.Def_AaronsonAmbainis_Pack_Main
import Definitions.hex_34.hex_7a.Def_AaronsonAmbainis_Dual_Main
import Definitions.hex_8f.hex_a2.Def_AaronsonAmbainis_MainTheorem
import Definitions.hex_cf.hex_67.Def_AaronsonAmbainis_Chain
import Theorems.hex_64.hex_cb.Thm_AaronsonAmbainis_packingBound
import Theorems.hex_6e.hex_e5.Thm_AaronsonAmbainis_rowBoundPM_of_packing


set_option autoImplicit true
open AaronsonAmbainis
namespace AaronsonAmbainis
theorem _root_.solution : RowBoundPM := rowBoundPM_of_packing packingBound
end AaronsonAmbainis
