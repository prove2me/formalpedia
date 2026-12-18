-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7161
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:12.912468+00:00
-- url     : https://prove2.me/submissions/d9c7f71a-ca0c-4243-83de-e31e523fcd46

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_75.hex_4c.Thm_OAI_UniversalTensorSquare_sg932
import Theorems.hex_c0.hex_20.Thm_OAI_UniversalTensorSquare_sg998

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,1,1,1,1,1,1,1,1] [6,6,3,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg932 _root_.OAI.UniversalTensorSquare.sg998

end UniversalTensorSquare
end
end OAI
