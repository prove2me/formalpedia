-- Prove2me | solution 1 for ULHC.front_to_back
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:34:17.439181+00:00
-- url     : https://prove2.me/submissions/ec1e0c8e-8494-4f51-8028-f459aec45bbf

import Definitions.hex_9a.hex_46.Def_ULHC_NearChain
import Definitions.hex_df.hex_6b.Def_ULHC_NearLemma
import Theorems.hex_92.hex_29.Thm_ULHC_Adj_symm
import Theorems.hex_a9.hex_3d.Thm_ULHC_Conn_symm
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans
import Theorems.hex_6a.hex_01.Thm_ULHC_DWalk_trans
import Theorems.hex_61.hex_f3.Thm_ULHC_Ends_conn
import Theorems.hex_bb.hex_4f.Thm_ULHC_PStep_symm
import Theorems.hex_2b.hex_9b.Thm_ULHC_ends_lat1
import Theorems.hex_2d.hex_0c.Thm_ULHC_ends_lat2


set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution {A : Finset Edge} {d : Pt} {s : Side} (h1 : lat1 d s ∈ A) (h2 : lat2 d s ∈ A)
    (hn : ¬ Conn A (front1 d s) (front2 d s)) : ¬ Conn A (back1 d s) (back2 d s) := fun h =>
  hn ((((ends_lat1 d s).conn h1).symm.trans h).trans ((ends_lat2 d s).conn h2))
end ULHC
