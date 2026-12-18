-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39942
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:56.216793+00:00
-- url     : https://prove2.me/submissions/453b6b6d-b8ef-4d33-94a4-880d657e8607

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_20.hex_8e.Thm_OAI_UniversalTensorSquare_sg20728
import Theorems.hex_44.hex_49.Thm_OAI_UniversalTensorSquare_sg16310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,9,6,5,2,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20728 _root_.OAI.UniversalTensorSquare.sg16310

end UniversalTensorSquare
end
end OAI
