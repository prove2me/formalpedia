-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26490
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:33:12.827139+00:00
-- url     : https://prove2.me/submissions/b24c5365-fdfe-4de3-870b-dc17ca869707

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_00.Thm_OAI_UniversalTensorSquare_sg11468
import Theorems.hex_40.hex_66.Thm_OAI_UniversalTensorSquare_sg6954

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,6,6,3,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg11468 _root_.OAI.UniversalTensorSquare.sg6954

end UniversalTensorSquare
end
end OAI
