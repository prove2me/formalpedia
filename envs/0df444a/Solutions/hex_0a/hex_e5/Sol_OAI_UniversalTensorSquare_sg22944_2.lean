-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg22944
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:13.429696+00:00
-- url     : https://prove2.me/submissions/205bbf04-3878-4f6e-bf71-a436be83e1b9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_6d.hex_d3.Thm_OAI_UniversalTensorSquare_sg339
import Theorems.hex_66.hex_2a.Thm_OAI_UniversalTensorSquare_sg19573

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,6,4,2,2,2,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg339 _root_.OAI.UniversalTensorSquare.sg19573

end UniversalTensorSquare
end
end OAI
