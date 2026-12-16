-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2281
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:38.970485+00:00
-- url     : https://prove2.me/submissions/49791de2-b627-4f4f-b454-86485b580192

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32
import Theorems.hex_82.hex_af.Thm_OAI_UniversalTensorSquare_sg313

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,2,2,1,1] [3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg32 _root_.OAI.UniversalTensorSquare.sg313

end UniversalTensorSquare
end
end OAI
