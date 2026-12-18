-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21694
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:48.831247+00:00
-- url     : https://prove2.me/submissions/c1fa154d-bbeb-4e4f-8143-9d059da50d8d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_8c.hex_48.Thm_OAI_UniversalTensorSquare_sg6310
import Theorems.hex_ef.hex_74.Thm_OAI_UniversalTensorSquare_sg7315

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,5,5,5,5,5,5,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6310 _root_.OAI.UniversalTensorSquare.sg7315

end UniversalTensorSquare
end
end OAI
