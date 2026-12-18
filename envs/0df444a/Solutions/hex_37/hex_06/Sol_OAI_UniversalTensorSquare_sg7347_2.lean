-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7347
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:35:06.256509+00:00
-- url     : https://prove2.me/submissions/0ff7e1d6-8174-4547-8d68-155fe83b2d34

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_47.Thm_OAI_UniversalTensorSquare_sg889
import Theorems.hex_f9.hex_fb.Thm_OAI_UniversalTensorSquare_sg1040

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,2,1,1,1,1,1,1,1,1] [5,5,3,3,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg889 _root_.OAI.UniversalTensorSquare.sg1040

end UniversalTensorSquare
end
end OAI
