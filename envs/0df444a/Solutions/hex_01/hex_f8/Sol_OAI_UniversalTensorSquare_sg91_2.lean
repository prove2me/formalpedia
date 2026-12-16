-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg91
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:27:15.227644+00:00
-- url     : https://prove2.me/submissions/2e2a3eeb-cc77-4f90-8099-9a6d095a366a

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_9a.hex_bf.Thm_OAI_UniversalTensorSquare_sg34

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,1,1] [3,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg34

end UniversalTensorSquare
end
end OAI
