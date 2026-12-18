-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg33872
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:08:52.878559+00:00
-- url     : https://prove2.me/submissions/4b23c061-1527-4a40-8e23-a022cb8dc800

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_80.hex_1f.Thm_OAI_UniversalTensorSquare_sg18909
import Theorems.hex_eb.hex_f3.Thm_OAI_UniversalTensorSquare_sg19743

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [11,11,9,9,6,3,2,2,2,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18909 _root_.OAI.UniversalTensorSquare.sg19743

end UniversalTensorSquare
end
end OAI
