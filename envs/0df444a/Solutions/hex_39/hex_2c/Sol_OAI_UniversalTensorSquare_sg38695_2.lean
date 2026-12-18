-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38695
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:18:38.225514+00:00
-- url     : https://prove2.me/submissions/225bcc4f-a3f2-4ad8-8a1b-0441552915f4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_b5.hex_70.Thm_OAI_UniversalTensorSquare_sg20507
import Theorems.hex_76.hex_05.Thm_OAI_UniversalTensorSquare_sg17472

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,8,6,6,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20507 _root_.OAI.UniversalTensorSquare.sg17472

end UniversalTensorSquare
end
end OAI
