-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25704
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T04:30:36.837366+00:00
-- url     : https://prove2.me/submissions/df29938b-5bf0-4d73-8ccc-c6db8233b880

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_64.hex_df.Thm_OAI_UniversalTensorSquare_sg8467
import Theorems.hex_a4.hex_83.Thm_OAI_UniversalTensorSquare_sg10392

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,4,3,3,2,2,2,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8467 _root_.OAI.UniversalTensorSquare.sg10392

end UniversalTensorSquare
end
end OAI
