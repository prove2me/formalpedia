-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9254
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:52:21.921163+00:00
-- url     : https://prove2.me/submissions/79b80f55-f100-43c1-b073-14d140a7c29b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a4.hex_ae.Thm_OAI_UniversalTensorSquare_sg1947
import Theorems.hex_22.hex_19.Thm_OAI_UniversalTensorSquare_sg839

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1,1,1] [6,4,4,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1947 _root_.OAI.UniversalTensorSquare.sg839

end UniversalTensorSquare
end
end OAI
