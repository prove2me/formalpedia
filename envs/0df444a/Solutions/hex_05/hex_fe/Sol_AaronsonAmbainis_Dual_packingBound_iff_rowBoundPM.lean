-- Prove2me | solution 1 for AaronsonAmbainis.Dual.packingBound_iff_rowBoundPM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T23:35:46.228141+00:00
-- url     : https://prove2.me/submissions/4d8b9ac1-ae9e-4292-9ede-a3cbbb26c241

import Definitions.hex_0f.hex_98.Def_AaronsonAmbainis_Dual_Cover
import Definitions.hex_40.hex_6d.Def_AaronsonAmbainis_Dual_RowAux
import Definitions.hex_8f.hex_a2.Def_AaronsonAmbainis_MainTheorem
import Definitions.hex_ce.hex_3a.Def_AaronsonAmbainis_Dual_Sanity
import Theorems.hex_3f.hex_35.Thm_AaronsonAmbainis_Dual_packingBound_of_rowBoundPM
import Theorems.hex_83.hex_c5.Thm_AaronsonAmbainis_Dual_exists_cover
import Theorems.hex_d7.hex_81.Thm_AaronsonAmbainis_Dual_rowBoundPM_of_packing_of_cover


set_option autoImplicit true
open AaronsonAmbainis
open AaronsonAmbainis.Dual
open Finset
namespace AaronsonAmbainis.Dual
theorem _root_.solution : PackingBound ↔ RowBoundPM :=
  ⟨fun h => rowBoundPM_of_packing_of_cover h (fun _ _ _ t K _ _ hp => exists_cover t K hp),
    packingBound_of_rowBoundPM⟩
end AaronsonAmbainis.Dual
