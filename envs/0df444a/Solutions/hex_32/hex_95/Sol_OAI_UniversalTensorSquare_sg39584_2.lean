-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg39584
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:33:18.905962+00:00
-- url     : https://prove2.me/submissions/dc35c98d-a83d-4fea-afc5-47d61da5e685

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_93.hex_43.Thm_OAI_UniversalTensorSquare_sg5
import Theorems.hex_b2.hex_aa.Thm_OAI_UniversalTensorSquare_sg14625
import Theorems.hex_9c.hex_9b.Thm_OAI_UniversalTensorSquare_sg20633

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [15,13,6,5,4,3,2,2,2,2,2,2,2,1,1] [12,11,9,6,5,5,5,3,2,1,1,1,1] := by
  have h12 : RowSquare [6,5,4,3,2,2,1,1,1,1,1,1,1,1,1] [8,7,6,3,2,2,2,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg5 _root_.OAI.UniversalTensorSquare.sg14625
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg20633

end UniversalTensorSquare
end
end OAI
