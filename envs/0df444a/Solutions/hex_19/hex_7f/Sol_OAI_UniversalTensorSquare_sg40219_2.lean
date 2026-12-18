-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40219
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:42.252487+00:00
-- url     : https://prove2.me/submissions/eb162239-7dbc-45af-a955-1c96bf7129ee

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1f.hex_92.Thm_OAI_UniversalTensorSquare_sg18911
import Theorems.hex_80.hex_09.Thm_OAI_UniversalTensorSquare_sg20254

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,6,2,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18911 _root_.OAI.UniversalTensorSquare.sg20254

end UniversalTensorSquare
end
end OAI
