-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg17296
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:54:34.239275+00:00
-- url     : https://prove2.me/submissions/7f98bdac-1c38-4b5c-bf97-a916db469d34

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_52.hex_62.Thm_OAI_UniversalTensorSquare_sg4467
import Theorems.hex_e5.hex_a2.Thm_OAI_UniversalTensorSquare_sg3329

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,6,3,3,2,2,1,1,1,1,1,1,1,1,1] [7,7,6,3,3,3,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4467 _root_.OAI.UniversalTensorSquare.sg3329

end UniversalTensorSquare
end
end OAI
