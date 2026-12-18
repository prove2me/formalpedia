-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24627
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:27:45.648077+00:00
-- url     : https://prove2.me/submissions/9b2d54f0-4f35-49e3-a052-e06b2d540f78

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_f4.hex_6b.Thm_OAI_UniversalTensorSquare_sg9827

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,6,5,5,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9827

end UniversalTensorSquare
end
end OAI
