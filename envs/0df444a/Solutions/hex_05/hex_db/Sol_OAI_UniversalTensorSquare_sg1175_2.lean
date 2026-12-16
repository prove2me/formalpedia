-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg1175
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:32.539285+00:00
-- url     : https://prove2.me/submissions/fa4f655a-ca09-4566-893f-bb89163edd2a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ed.hex_c9.Thm_OAI_UniversalTensorSquare_sg36
import Theorems.hex_21.hex_85.Thm_OAI_UniversalTensorSquare_sg96

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1,1,1] [9,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg36 _root_.OAI.UniversalTensorSquare.sg96

end UniversalTensorSquare
end
end OAI
