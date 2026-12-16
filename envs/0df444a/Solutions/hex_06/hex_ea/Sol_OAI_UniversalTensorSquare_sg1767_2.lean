-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1767
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:44:56.295266+00:00
-- url     : https://prove2.me/submissions/ec85cc77-e024-4624-b8d0-60e09860e103

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_45.Thm_OAI_UniversalTensorSquare_sg525
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,2,1,1,1,1] [3,3,3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg525 _root_.OAI.UniversalTensorSquare.sg4

end UniversalTensorSquare
end
end OAI
