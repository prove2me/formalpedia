-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29510
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:01:35.410003+00:00
-- url     : https://prove2.me/submissions/aea983ec-bcb6-4f36-8a8d-a3fba554ebc7

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794
import Theorems.hex_42.hex_43.Thm_OAI_UniversalTensorSquare_sg9271

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,5,5,5,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8794 _root_.OAI.UniversalTensorSquare.sg9271

end UniversalTensorSquare
end
end OAI
