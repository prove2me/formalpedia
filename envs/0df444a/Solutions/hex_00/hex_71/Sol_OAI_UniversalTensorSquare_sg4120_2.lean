-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg4120
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-16T04:22:24.811982+00:00
-- url     : https://prove2.me/submissions/59c36350-475d-433b-86f0-570a74db8d05

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c2.hex_4c.Thm_OAI_UniversalTensorSquare_sg759
import Theorems.hex_7c.hex_d3.Thm_OAI_UniversalTensorSquare_sg74

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [6,4,3,2,1] [3,3,3,3,3,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg759 _root_.OAI.UniversalTensorSquare.sg74

end UniversalTensorSquare
end
end OAI
