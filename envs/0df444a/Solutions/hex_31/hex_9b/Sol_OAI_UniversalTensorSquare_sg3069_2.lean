-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3069
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:57.37152+00:00
-- url     : https://prove2.me/submissions/e3a635dd-5884-43e0-a67e-dc4aacc8bb51

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c2.hex_35.Thm_OAI_UniversalTensorSquare_sg637
import Theorems.hex_55.hex_54.Thm_OAI_UniversalTensorSquare_sg32

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,3] [3,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg637 _root_.OAI.UniversalTensorSquare.sg32

end UniversalTensorSquare
end
end OAI
