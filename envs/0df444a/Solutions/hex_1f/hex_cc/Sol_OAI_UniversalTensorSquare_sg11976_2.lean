-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg11976
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:50:14.932285+00:00
-- url     : https://prove2.me/submissions/923cc76f-f160-43ab-90a8-df80a19a2f78

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_68.hex_b7.Thm_OAI_UniversalTensorSquare_sg13
import Theorems.hex_d3.hex_c8.Thm_OAI_UniversalTensorSquare_sg113
import Theorems.hex_f7.hex_cd.Thm_OAI_UniversalTensorSquare_sg2046

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [6,5,4,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [4,3,1,1,1,1] [8,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg13 _root_.OAI.UniversalTensorSquare.sg113
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg2046

end UniversalTensorSquare
end
end OAI
