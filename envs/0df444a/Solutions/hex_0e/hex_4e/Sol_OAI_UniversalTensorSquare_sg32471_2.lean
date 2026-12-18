-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg32471
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:06:37.414849+00:00
-- url     : https://prove2.me/submissions/1db39794-2c7e-4d27-8f61-80dcfcd17a20

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_55.hex_c9.Thm_OAI_UniversalTensorSquare_sg20524
import Theorems.hex_e7.hex_48.Thm_OAI_UniversalTensorSquare_sg17201

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [10,10,10,9,9,5,3,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20524 _root_.OAI.UniversalTensorSquare.sg17201

end UniversalTensorSquare
end
end OAI
