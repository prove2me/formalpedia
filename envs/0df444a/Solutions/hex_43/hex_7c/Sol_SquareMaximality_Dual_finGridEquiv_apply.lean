-- Prove2me | solution 1 for SquareMaximality.Dual.finGridEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:55.370033+00:00
-- url     : https://prove2.me/submissions/1ce3e436-3fd2-4a49-a2aa-ed519342ec67

import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
namespace SquareMaximality.Dual
theorem _root_.solution (R S : ℕ) (p : Fin (R + 1) × Fin (S + 1)) :
    (finGridEquiv R S p).1 = finPoint p := rfl
end SquareMaximality.Dual
