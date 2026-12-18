-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg29826
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:02:38.637389+00:00
-- url     : https://prove2.me/submissions/164d1c86-fcb7-4537-915b-415871af90bd

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_33.hex_43.Thm_OAI_UniversalTensorSquare_sg8794
import Theorems.hex_56.hex_86.Thm_OAI_UniversalTensorSquare_sg9285

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,7,7,4,4,2,2,1,1,1,1,1,1,1] :=
  rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8794 _root_.OAI.UniversalTensorSquare.sg9285

end UniversalTensorSquare
end
end OAI
