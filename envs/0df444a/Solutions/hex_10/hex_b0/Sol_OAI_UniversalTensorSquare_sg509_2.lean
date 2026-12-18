-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg509
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:28:29.552217+00:00
-- url     : https://prove2.me/submissions/1147efbb-f4da-4e12-8f84-6c70a1408a9d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [3,3,1,1,1] [9] :=
  (rowSquare_trivial [3,3,1,1,1] (by decide))

end UniversalTensorSquare
end
end OAI
