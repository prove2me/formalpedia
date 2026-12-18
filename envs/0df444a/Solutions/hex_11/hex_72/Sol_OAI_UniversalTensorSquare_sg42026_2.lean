-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg42026
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:24:33.396499+00:00
-- url     : https://prove2.me/submissions/93a40ff1-5bd8-4fdb-89a6-498d30492fea

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_07.hex_a9.Thm_OAI_UniversalTensorSquare_sg20498
import Theorems.hex_60.hex_47.Thm_OAI_UniversalTensorSquare_sg18098

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,9,8,8,3,3,2,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20498 _root_.OAI.UniversalTensorSquare.sg18098

end UniversalTensorSquare
end
end OAI
