-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg7250
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:34:48.960115+00:00
-- url     : https://prove2.me/submissions/45e5f983-6433-44b1-b0e6-f73af76872bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cb.hex_81.Thm_OAI_UniversalTensorSquare_sg838
import Theorems.hex_e0.hex_43.Thm_OAI_UniversalTensorSquare_sg1006

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,5,2,2,1,1,1,1,1,1] [5,5,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg838 _root_.OAI.UniversalTensorSquare.sg1006

end UniversalTensorSquare
end
end OAI
