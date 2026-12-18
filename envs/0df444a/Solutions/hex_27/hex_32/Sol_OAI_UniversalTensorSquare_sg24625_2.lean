-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24625
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:45.269486+00:00
-- url     : https://prove2.me/submissions/c77a4035-73c0-4147-ba1f-688f6e36b59f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_9a.hex_4d.Thm_OAI_UniversalTensorSquare_sg9850

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,5,5,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9850

end UniversalTensorSquare
end
end OAI
