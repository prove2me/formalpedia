-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37820
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:34:07.866185+00:00
-- url     : https://prove2.me/submissions/c94a13fc-5296-4588-8659-95f2c2ca8afb

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_7f.hex_c4.Thm_OAI_UniversalTensorSquare_sg13601
import Theorems.hex_e6.hex_dd.Thm_OAI_UniversalTensorSquare_sg20712

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,6,6,6,4,2,2,2,2,2,1] := by
  have h12 : RowSquare [6,5,3,3,3,2,1,1,1,1,1,1,1,1,1] [8,8,4,4,3,3,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg13601
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20712

end UniversalTensorSquare
end
end OAI
