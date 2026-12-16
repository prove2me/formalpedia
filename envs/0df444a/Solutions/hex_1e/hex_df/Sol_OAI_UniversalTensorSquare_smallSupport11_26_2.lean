-- Prove2me | solution 2 for OAI.UniversalTensorSquare.smallSupport11_26
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T03:39:33.217646+00:00
-- url     : https://prove2.me/submissions/618ced94-7e6e-4837-b406-61418dd70acf

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_a8.hex_8a.Thm_OAI_UniversalTensorSquare_sg65
import Theorems.hex_b6.hex_66.Thm_OAI_UniversalTensorSquare_sg23

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [4,3,3,1] [9,2] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg65 _root_.OAI.UniversalTensorSquare.sg23

end UniversalTensorSquare
end
end OAI
