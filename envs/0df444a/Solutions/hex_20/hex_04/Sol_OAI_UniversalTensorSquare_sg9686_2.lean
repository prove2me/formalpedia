-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg9686
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:57:55.080626+00:00
-- url     : https://prove2.me/submissions/5df9c4e1-121b-45ec-b112-c85b0d658674

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_01.hex_45.Thm_OAI_UniversalTensorSquare_sg1755
import Theorems.hex_13.hex_6f.Thm_OAI_UniversalTensorSquare_sg1002

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,1,1,1,1,1,1,1,1,1] [5,3,2,2,2,2,2,2,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1755 _root_.OAI.UniversalTensorSquare.sg1002

end UniversalTensorSquare
end
end OAI
