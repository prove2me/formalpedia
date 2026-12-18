-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24092
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:26:44.731533+00:00
-- url     : https://prove2.me/submissions/1eb5d7d4-8f29-4e2b-b4ff-5dd68a869c54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_1d.hex_7b.Thm_OAI_UniversalTensorSquare_sg8665
import Theorems.hex_52.hex_9b.Thm_OAI_UniversalTensorSquare_sg9985

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,7,6,5,3,3,3,2,2,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8665 _root_.OAI.UniversalTensorSquare.sg9985

end UniversalTensorSquare
end
end OAI
