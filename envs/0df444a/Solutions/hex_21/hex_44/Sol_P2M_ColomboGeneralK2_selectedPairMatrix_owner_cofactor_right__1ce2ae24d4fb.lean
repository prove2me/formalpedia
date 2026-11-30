-- Prove2me | solution 1 for P2M_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right__1ce2ae24d4fb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:17.682851+00:00
-- url     : https://prove2.me/submissions/006c6488-3037-43a2-a5b8-35c9271a9b10

import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Mathlib.Data.List.Sublists
import Definitions.hex_f0.hex_fd.Def_ColomboGeneralK2_GeneralADPf
import Theorems.hex_ad.hex_69.Thm_ColomboGeneralK2_selectedPairMatrix_owner_cofactor_right

set_option autoImplicit true
open ColomboGeneralK2
variable {R I ρ : Type*}
namespace ColomboGeneralK2
theorem _root_.solution {n : Nat}
    (Z : I → Fin (2 * (n + 1)) → Fin 2 → R)
    (pairs : List.Vector I (n + 1)) (h : Fin (n + 1)) (k : Fin (2 * n + 1)) :
    ((selectedPairMatrix Z pairs).submatrix Fin.succ
        ((pairColumnEquiv (n + 1)) (h, 1)).succAbove).submatrix
          k.succAbove (reducedPairCol h).succAbove =
      selectedPairMatrix (eraseFirstPartnerRows Z k) (erasePairVector pairs h) :=
  selectedPairMatrix_owner_cofactor_right Z pairs h k
end ColomboGeneralK2
