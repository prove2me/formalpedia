-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12007
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:51:02.675336+00:00
-- url     : https://prove2.me/submissions/b33e4b52-9c1f-4243-86d2-c8146c7781aa

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_95.hex_56.Thm_OAI_UniversalTensorSquare_sg809
import Theorems.hex_49.hex_76.Thm_OAI_UniversalTensorSquare_sg2552

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,5,4,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg809 _root_.OAI.UniversalTensorSquare.sg2552

end UniversalTensorSquare
end
end OAI
