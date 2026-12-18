-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg21732
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T02:56:50.522495+00:00
-- url     : https://prove2.me/submissions/bdb686a6-8ebc-465c-a4fd-a35fa3624e2d

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_05.hex_43.Thm_OAI_UniversalTensorSquare_sg6472
import Theorems.hex_55.hex_7c.Thm_OAI_UniversalTensorSquare_sg6650

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [11,9,4,3,2,2,2,2,2,1,1] [8,6,6,5,4,4,4,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6472 _root_.OAI.UniversalTensorSquare.sg6650

end UniversalTensorSquare
end
end OAI
