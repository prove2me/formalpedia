-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg38571
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:17:56.508746+00:00
-- url     : https://prove2.me/submissions/5f0fb8da-6159-41d7-be36-f20927402c01

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_5d.hex_36.Thm_OAI_UniversalTensorSquare_sg17464

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,10,9,7,7,4,3,3,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17464

end UniversalTensorSquare
end
end OAI
