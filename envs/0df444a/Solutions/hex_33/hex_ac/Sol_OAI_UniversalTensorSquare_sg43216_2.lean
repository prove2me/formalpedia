-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg43216
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:25:55.737464+00:00
-- url     : https://prove2.me/submissions/678968dd-e2cc-4ecb-a724-63fd0400e77d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_19.hex_ef.Thm_OAI_UniversalTensorSquare_sg18910
import Theorems.hex_dc.hex_dc.Thm_OAI_UniversalTensorSquare_sg20310

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [14,10,7,7,5,5,4,2,2,2,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg18910 _root_.OAI.UniversalTensorSquare.sg20310

end UniversalTensorSquare
end
end OAI
