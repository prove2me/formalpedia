-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26631
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:34:03.493065+00:00
-- url     : https://prove2.me/submissions/7d37b43a-2938-4cf8-9e22-53ac478c9b9e

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_74.hex_c2.Thm_OAI_UniversalTensorSquare_sg8861
import Theorems.hex_56.hex_f7.Thm_OAI_UniversalTensorSquare_sg9067

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,4,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8861 _root_.OAI.UniversalTensorSquare.sg9067

end UniversalTensorSquare
end
end OAI
