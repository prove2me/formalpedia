-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg3540
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:20:59.134906+00:00
-- url     : https://prove2.me/submissions/2749b665-a8e3-48b2-b7f0-4b8c02350612

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_78.hex_fe.Thm_OAI_UniversalTensorSquare_sg0
import Theorems.hex_7f.hex_83.Thm_OAI_UniversalTensorSquare_sg2714

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,2,1,1,1,1,1] [4,3,3,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg0 _root_.OAI.UniversalTensorSquare.sg2714

end UniversalTensorSquare
end
end OAI
