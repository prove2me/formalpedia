-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg23311
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:24:34.275982+00:00
-- url     : https://prove2.me/submissions/64408b7e-240e-4b10-92e5-c2ceb295c4a2

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_56.hex_d5.Thm_OAI_UniversalTensorSquare_sg6444
import Theorems.hex_73.hex_48.Thm_OAI_UniversalTensorSquare_sg6790

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [10,7,4,3,3,3,3,3,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6444 _root_.OAI.UniversalTensorSquare.sg6790

end UniversalTensorSquare
end
end OAI
