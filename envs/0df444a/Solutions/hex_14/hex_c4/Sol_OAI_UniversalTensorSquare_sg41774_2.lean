-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg41774
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:23:39.948391+00:00
-- url     : https://prove2.me/submissions/791450b0-83f8-4d0b-8860-8a48b0be01d0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_cf.Thm_OAI_UniversalTensorSquare_sg20864
import Theorems.hex_56.hex_e1.Thm_OAI_UniversalTensorSquare_sg15936

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [13,10,8,8,5,4,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20864 _root_.OAI.UniversalTensorSquare.sg15936

end UniversalTensorSquare
end
end OAI
