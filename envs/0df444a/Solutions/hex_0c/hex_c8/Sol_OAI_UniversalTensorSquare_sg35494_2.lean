-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg35494
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:11:14.931541+00:00
-- url     : https://prove2.me/submissions/58ef8a0b-2e3e-497f-bbc2-ed72bec826f0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_f4.hex_f4.Thm_OAI_UniversalTensorSquare_sg20533
import Theorems.hex_5d.hex_6c.Thm_OAI_UniversalTensorSquare_sg17448

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,7,6,6,6,6,5,5,4,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20533 _root_.OAI.UniversalTensorSquare.sg17448

end UniversalTensorSquare
end
end OAI
