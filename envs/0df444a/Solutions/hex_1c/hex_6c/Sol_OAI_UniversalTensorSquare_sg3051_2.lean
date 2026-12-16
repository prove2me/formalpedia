-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3051
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:22.897694+00:00
-- url     : https://prove2.me/submissions/96039ff6-71ab-4198-91aa-510b36495789

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_82.hex_cd.Thm_OAI_UniversalTensorSquare_sg12
import Theorems.hex_72.hex_e8.Thm_OAI_UniversalTensorSquare_sg1032

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1] [6,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg12 _root_.OAI.UniversalTensorSquare.sg1032

end UniversalTensorSquare
end
end OAI
