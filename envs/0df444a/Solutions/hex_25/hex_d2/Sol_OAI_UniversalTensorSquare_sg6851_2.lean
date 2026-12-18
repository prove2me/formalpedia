-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg6851
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T01:33:29.866932+00:00
-- url     : https://prove2.me/submissions/21097958-52d7-4e0b-a09c-eac1900b78c0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_85.hex_fe.Thm_OAI_UniversalTensorSquare_sg595
import Theorems.hex_d4.hex_73.Thm_OAI_UniversalTensorSquare_sg1418

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [5,4,2,2,1,1,1,1,1,1,1] [6,5,2,2,2,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg595 _root_.OAI.UniversalTensorSquare.sg1418

end UniversalTensorSquare
end
end OAI
