-- Prove2me | solution 1 for final_result
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T21:41:27.843808+00:00
-- url     : https://prove2.me/submissions/e8691364-d2c0-425b-9105-f79a17a21fa7

import Definitions.hex_ec.hex_cf.Def_Polychromatic_Existence
import Definitions.hex_25.hex_32.Def_Polychromatic_PolychromNumber
import Definitions.hex_7c.hex_9b.Def_Polychromatic_FourThree_Compute
import Definitions.hex_02.hex_a9.Def_Polychromatic_FourThree_Combi
import Definitions.hex_c0.hex_5f.Def_Polychromatic_Main
import Theorems.hex_de.hex_0b.Thm_allC_289
import Theorems.hex_31.hex_7c.Thm_normal_bit
import Theorems.hex_ec.hex_55.Thm_suffices_cases
import Theorems.hex_e3.hex_89.Thm_suffices_flip
import Theorems.hex_83.hex_8f.Thm_suffices_gcd
import Theorems.hex_e6.hex_92.Thm_suffices_minimal
import Theorems.hex_dd.hex_99.Thm_suffices_nat
import Theorems.hex_a9.hex_0d.Thm_suffices_triple


set_option autoImplicit true

theorem _root_.solution (S : Finset ℤ) (hS : S.card = 4) :
    HasPolychromColouring (Fin 3) S :=
-- ANCHOR_END: final
  suffices_minimal
    (suffices_triple
      (suffices_flip
        (suffices_gcd
          (suffices_cases _
            (suffices_nat _ allC_289)
          normal_bit)))) _ hS
