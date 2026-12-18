-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33371
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:07:53.452916+00:00
-- url     : https://prove2.me/submissions/deb42f78-12ed-4cf1-ac16-a040f5cd3bb9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_5a.hex_5c.Thm_OAI_UniversalTensorSquare_sg20511
import Theorems.hex_7d.hex_46.Thm_OAI_UniversalTensorSquare_sg17277

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,10,10,9,8,3,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20511 _root_.OAI.UniversalTensorSquare.sg17277

end UniversalTensorSquare
end
end OAI
