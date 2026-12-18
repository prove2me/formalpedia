-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22526
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:29.320309+00:00
-- url     : https://prove2.me/submissions/e7e70366-e0b0-4b33-bda3-3a11089dc36d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_e7.Thm_OAI_UniversalTensorSquare_sg287
import Theorems.hex_18.hex_0a.Thm_OAI_UniversalTensorSquare_sg720
import Theorems.hex_ce.hex_ca.Thm_OAI_UniversalTensorSquare_sg8715

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,4,4,3,3,2,2,1,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [5,3,3,2,1,1,1,1,1] [12,2,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg287 _root_.OAI.UniversalTensorSquare.sg720
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg8715

end UniversalTensorSquare
end
end OAI
