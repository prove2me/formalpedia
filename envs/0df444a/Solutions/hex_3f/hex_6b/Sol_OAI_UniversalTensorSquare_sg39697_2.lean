-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39697
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:20:46.452309+00:00
-- url     : https://prove2.me/submissions/fd219b6b-7fdc-4d72-a3ab-c3b10fba8586

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_ae.hex_3d.Thm_OAI_UniversalTensorSquare_sg20506
import Theorems.hex_86.hex_89.Thm_OAI_UniversalTensorSquare_sg17540

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,7,6,5,3,2,2,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg20506 _root_.OAI.UniversalTensorSquare.sg17540

end UniversalTensorSquare
end
end OAI
