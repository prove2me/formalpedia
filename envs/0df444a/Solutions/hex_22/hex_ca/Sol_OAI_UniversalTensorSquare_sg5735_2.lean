-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg5735
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:27:02.129799+00:00
-- url     : https://prove2.me/submissions/d52378a0-cccd-400e-959f-dfc3756245f6

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_99.hex_02.Thm_OAI_UniversalTensorSquare_rowSquare_trivial
import Theorems.hex_8f.hex_7f.Thm_OAI_UniversalTensorSquare_sg235

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [8,3,2,1,1,1,1,1] [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) (rowSquare_trivial [7,2,1] (by decide)) _root_.OAI.UniversalTensorSquare.sg235

end UniversalTensorSquare
end
end OAI
