-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25290
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:28:42.596303+00:00
-- url     : https://prove2.me/submissions/678cd663-d4e4-4274-a073-a48d6062b289

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_97.hex_53.Thm_OAI_UniversalTensorSquare_sg8365
import Theorems.hex_32.hex_94.Thm_OAI_UniversalTensorSquare_sg10615

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,8,6,6,4,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8365 _root_.OAI.UniversalTensorSquare.sg10615

end UniversalTensorSquare
end
end OAI
