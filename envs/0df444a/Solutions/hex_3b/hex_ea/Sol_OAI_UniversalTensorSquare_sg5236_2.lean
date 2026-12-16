-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5236
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:25:51.162862+00:00
-- url     : https://prove2.me/submissions/739ee12c-6062-4db2-940f-ca9474224732

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e6.hex_d5.Thm_OAI_UniversalTensorSquare_sg178
import Theorems.hex_5d.hex_69.Thm_OAI_UniversalTensorSquare_sg1416

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,4,2,2,1,1,1,1,1,1] [3,3,3,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg178 _root_.OAI.UniversalTensorSquare.sg1416

end UniversalTensorSquare
end
end OAI
