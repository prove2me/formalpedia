-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg12285
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:52:00.705492+00:00
-- url     : https://prove2.me/submissions/80d92f03-17ad-4c7b-a4d1-fc95c0c564b4

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_fd.hex_20.Thm_OAI_UniversalTensorSquare_sg2587
import Theorems.hex_87.hex_03.Thm_OAI_UniversalTensorSquare_sg778

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,6,2,2,2,2,1,1] [9,3,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg2587 _root_.OAI.UniversalTensorSquare.sg778

end UniversalTensorSquare
end
end OAI
