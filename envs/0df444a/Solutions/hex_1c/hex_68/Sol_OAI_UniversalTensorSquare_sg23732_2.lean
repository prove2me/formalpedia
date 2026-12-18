-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23732
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:25:18.144334+00:00
-- url     : https://prove2.me/submissions/e58cc07b-1aad-4b3f-83bd-1d54292d7472

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_e7.hex_c9.Thm_OAI_UniversalTensorSquare_sg8884
import Theorems.hex_35.hex_c6.Thm_OAI_UniversalTensorSquare_sg9106

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,5,5,5,4,4,4,3,3,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8884 _root_.OAI.UniversalTensorSquare.sg9106

end UniversalTensorSquare
end
end OAI
