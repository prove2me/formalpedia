-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23827
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:34.633486+00:00
-- url     : https://prove2.me/submissions/26050fa4-cf84-42f5-998a-3752d17680c7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861
import Theorems.hex_4d.hex_46.Thm_OAI_UniversalTensorSquare_sg8986

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,6,5,5,5,4,4,4,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8861 _root_.OAI.UniversalTensorSquare.sg8986

end UniversalTensorSquare
end
end OAI
