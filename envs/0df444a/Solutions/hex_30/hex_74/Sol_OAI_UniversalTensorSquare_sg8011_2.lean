-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg8011
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:43:40.317492+00:00
-- url     : https://prove2.me/submissions/bc0d1487-22ae-4131-9260-4f1d7c447ebc

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_21.hex_9f.Thm_OAI_UniversalTensorSquare_sg942
import Theorems.hex_1e.hex_3d.Thm_OAI_UniversalTensorSquare_sg891

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [10,3,3,2,1,1] [4,4,4,4,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg942 _root_.OAI.UniversalTensorSquare.sg891

end UniversalTensorSquare
end
end OAI
