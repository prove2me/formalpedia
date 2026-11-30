-- Prove2me | solution 1 for hasPolychromColouring_of_zmod_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T08:50:40.186193+00:00
-- url     : https://prove2.me/submissions/f3927c3e-e489-40e3-9729-12f9e234e97a

import Definitions.hex_0e.hex_30.Def_Polychromatic_FourThree_Combi_BlockColour
import Definitions.hex_f4.hex_d8.Def_Polychromatic_FourThree_Combi_CaseOne
import Definitions.hex_48.hex_5b.Def_Polychromatic_FourThree_Combi_CaseTwo
import Definitions.hex_02.hex_a9.Def_Polychromatic_FourThree_Combi
import Theorems.hex_dc.hex_a0.Thm_HasPolychromColouring_of_image
import Theorems.hex_78.hex_17.Thm_hasPolychromColouring_fin_of_le
import Theorems.hex_0d.hex_b6.Thm_hasPolychromColouring_neg
import Theorems.hex_1d.hex_66.Thm_hasPolychromColouring_univ
import Theorems.hex_a9.hex_3f.Thm_le_polychromNumber
import Theorems.hex_1e.hex_b0.Thm_polychromNumber_pair
import Theorems.hex_91.hex_5e.Thm_polychromNumber_singleton
import Theorems.hex_ac.hex_59.Thm_polychromNumber_univ
import Theorems.hex_dc.hex_b1.Thm_polychromNumber_zmod
attribute [local simp] hasPolychromColouring_neg
attribute [local simp] hasPolychromColouring_univ
attribute [local simp] polychromNumber_pair
attribute [local simp] polychromNumber_singleton
attribute [local simp] polychromNumber_univ



set_option autoImplicit true
open Finset Pointwise
theorem _root_.solution {a b c : ℤ} {m : ℕ}
    (hm_eq : (m : ℤ) = c - a + b)
    (h : HasPolychromColouring (Fin 3) (zmod_set m a b)) :
    HasPolychromColouring (Fin 3) ({0, a, b, c} : Finset ℤ) := by
  apply HasPolychromColouring.of_image (Int.castAddHom (ZMod m))
  change HasPolychromColouring (Fin 3) (({0, a, b, c} : Finset ℤ).image (Int.cast : ℤ → ZMod m))
  apply hasPolychromColouring_fin_of_le (by simp)
  rw [polychromNumber_zmod hm_eq]
  exact le_polychromNumber h
