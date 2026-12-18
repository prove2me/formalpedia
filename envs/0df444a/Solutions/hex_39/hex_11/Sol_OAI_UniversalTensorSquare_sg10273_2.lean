-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg10273
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:47:43.107485+00:00
-- url     : https://prove2.me/submissions/3cde8c1d-5dfc-426d-81bf-b9d5b9d6cd29

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_31.hex_c7.Thm_OAI_UniversalTensorSquare_sg1334
import Theorems.hex_19.hex_5b.Thm_OAI_UniversalTensorSquare_sg1337

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,1,1,1,1,1,1,1,1,1,1] [6,4,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg1334 _root_.OAI.UniversalTensorSquare.sg1337

end UniversalTensorSquare
end
end OAI
