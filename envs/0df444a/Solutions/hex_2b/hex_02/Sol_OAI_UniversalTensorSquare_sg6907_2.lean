-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6907
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:30.407366+00:00
-- url     : https://prove2.me/submissions/7edc8fbe-3f1b-4ee4-b10f-6048d4f264bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_2d.hex_46.Thm_OAI_UniversalTensorSquare_sg997
import Theorems.hex_83.hex_7f.Thm_OAI_UniversalTensorSquare_sg999

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,1,1,1,1,1,1,1,1,1,1] [4,3,3,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg997 _root_.OAI.UniversalTensorSquare.sg999

end UniversalTensorSquare
end
end OAI
