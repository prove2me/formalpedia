-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg28845
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:00:36.836766+00:00
-- url     : https://prove2.me/submissions/507e2e7b-ff8b-43da-9384-44fe32d0346c

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_7d.hex_f3.Thm_OAI_UniversalTensorSquare_sg8726
import Theorems.hex_91.hex_ff.Thm_OAI_UniversalTensorSquare_sg9538

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,6,5,5,5,4,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8726 _root_.OAI.UniversalTensorSquare.sg9538

end UniversalTensorSquare
end
end OAI
