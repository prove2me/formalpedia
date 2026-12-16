-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5672
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:26:39.456764+00:00
-- url     : https://prove2.me/submissions/f77ec8e3-c26f-4109-8139-27f0cca966e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_cd.hex_e7.Thm_OAI_UniversalTensorSquare_sg474
import Theorems.hex_10.hex_b0.Thm_OAI_UniversalTensorSquare_sg509

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,5,2,2,2,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg474 _root_.OAI.UniversalTensorSquare.sg509

end UniversalTensorSquare
end
end OAI
