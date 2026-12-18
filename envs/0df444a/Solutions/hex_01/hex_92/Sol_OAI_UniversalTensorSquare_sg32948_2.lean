-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32948
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:10.696521+00:00
-- url     : https://prove2.me/submissions/dc433da9-e3e6-4311-b17e-519d50230c2f

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b0.hex_9f.Thm_OAI_UniversalTensorSquare_sg14311
import Theorems.hex_c2.hex_da.Thm_OAI_UniversalTensorSquare_sg21348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,9,8,8,8,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg14311 _root_.OAI.UniversalTensorSquare.sg21348

end UniversalTensorSquare
end
end OAI
