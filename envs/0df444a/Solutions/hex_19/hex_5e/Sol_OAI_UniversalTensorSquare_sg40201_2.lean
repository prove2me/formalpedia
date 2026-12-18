-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg40201
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:21:41.431489+00:00
-- url     : https://prove2.me/submissions/89b5bb0a-0570-44e8-b2c9-41578d8c5c00

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_13.hex_57.Thm_OAI_UniversalTensorSquare_sg20509
import Theorems.hex_8d.hex_e3.Thm_OAI_UniversalTensorSquare_sg17720

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,12,7,7,7,4,3,3,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20509 _root_.OAI.UniversalTensorSquare.sg17720

end UniversalTensorSquare
end
end OAI
