-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg36221
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:13:44.951252+00:00
-- url     : https://prove2.me/submissions/00fc7a22-584c-436c-8e6f-d608788ed717

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_0d.Thm_OAI_UniversalTensorSquare_sg19620
import Theorems.hex_49.hex_19.Thm_OAI_UniversalTensorSquare_sg19272

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,8,8,8,7,5,4,4,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg19620 _root_.OAI.UniversalTensorSquare.sg19272

end UniversalTensorSquare
end
end OAI
