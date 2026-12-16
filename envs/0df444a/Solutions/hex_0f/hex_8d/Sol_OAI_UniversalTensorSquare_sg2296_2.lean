-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg2296
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:46:40.170021+00:00
-- url     : https://prove2.me/submissions/08df54bd-4a0d-4b33-b2fa-02e6752a227b

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_2f.hex_33.Thm_OAI_UniversalTensorSquare_sg915

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [7,3,1,1,1] [3,3,3,2,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg915

end UniversalTensorSquare
end
end OAI
