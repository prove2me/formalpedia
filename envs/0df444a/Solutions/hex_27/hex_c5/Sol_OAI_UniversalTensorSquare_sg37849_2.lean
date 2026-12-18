-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg37849
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:30:37.690805+00:00
-- url     : https://prove2.me/submissions/eee0e52e-515c-4c6e-aabf-06f9d91fff54

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_e7.Thm_OAI_UniversalTensorSquare_sg287
import Theorems.hex_f5.hex_20.Thm_OAI_UniversalTensorSquare_sg11213
import Theorems.hex_0e.hex_20.Thm_OAI_UniversalTensorSquare_sg18285

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,7,7,5,5,4,4,3,2,1,1,1] := by
  have h12 : RowSquare [8,7,3,2,1,1,1,1,1,1,1,1,1,1,1] [9,6,6,5,3,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg287 _root_.OAI.UniversalTensorSquare.sg11213
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg18285

end UniversalTensorSquare
end
end OAI
