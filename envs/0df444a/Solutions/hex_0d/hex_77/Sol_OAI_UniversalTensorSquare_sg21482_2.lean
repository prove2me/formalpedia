-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21482
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:46.999679+00:00
-- url     : https://prove2.me/submissions/88e53861-6caf-4403-adc1-bc2ba4cbd6c8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_d8.hex_c7.Thm_OAI_UniversalTensorSquare_sg2569
import Theorems.hex_88.hex_8c.Thm_OAI_UniversalTensorSquare_sg8466

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,8,4,3,2,2,2,2,1,1] [10,4,4,3,2,2,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2569 _root_.OAI.UniversalTensorSquare.sg8466

end UniversalTensorSquare
end
end OAI
