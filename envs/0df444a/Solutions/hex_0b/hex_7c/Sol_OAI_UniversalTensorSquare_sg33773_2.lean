-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33773
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:24.563999+00:00
-- url     : https://prove2.me/submissions/ce276f74-85d1-46eb-a6dc-b74cadfcf7f6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a6.hex_97.Thm_OAI_UniversalTensorSquare_sg18917
import Theorems.hex_86.hex_63.Thm_OAI_UniversalTensorSquare_sg19640

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,8,8,4,3,3,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18917 _root_.OAI.UniversalTensorSquare.sg19640

end UniversalTensorSquare
end
end OAI
