-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21974
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:58:25.370875+00:00
-- url     : https://prove2.me/submissions/1372432e-7cdb-423b-ad03-e94420a35ca3

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fe.hex_ea.Thm_OAI_UniversalTensorSquare_sg6309
import Theorems.hex_80.hex_ea.Thm_OAI_UniversalTensorSquare_sg7374

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,8,6,6,4,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6309 _root_.OAI.UniversalTensorSquare.sg7374

end UniversalTensorSquare
end
end OAI
