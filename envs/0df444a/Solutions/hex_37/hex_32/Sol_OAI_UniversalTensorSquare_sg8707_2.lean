-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8707
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:50:39.217641+00:00
-- url     : https://prove2.me/submissions/472ad4d4-1a52-424a-a1bd-29e538e63e0e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889
import Theorems.hex_66.hex_51.Thm_OAI_UniversalTensorSquare_sg1338

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1] [5,5,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg889 _root_.OAI.UniversalTensorSquare.sg1338

end UniversalTensorSquare
end
end OAI
