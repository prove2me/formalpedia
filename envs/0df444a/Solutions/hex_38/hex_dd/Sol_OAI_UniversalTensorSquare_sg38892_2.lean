-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38892
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:19:00.637503+00:00
-- url     : https://prove2.me/submissions/56e19ba2-3adb-40a2-b91f-2c7776bd07b2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_32.hex_e9.Thm_OAI_UniversalTensorSquare_sg20859
import Theorems.hex_31.hex_74.Thm_OAI_UniversalTensorSquare_sg15774

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,9,8,3,2,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20859 _root_.OAI.UniversalTensorSquare.sg15774

end UniversalTensorSquare
end
end OAI
