-- Prove2me | Definitions.hex_96.hex_57.Def_row23_rh_supp_RH66388EdgeAllPieces
-- name    : row23_rh_supp_RH66388EdgeAllPieces
-- status  : Definition
-- author  : @abcdefg
-- created : 2026-11-13T22:47:35.898594+00:00
-- url     : https://prove2.me/theorems/96575225-6aa4-4039-8246-636b11dac771
-- title:
--   Row 23 RH support: RH66388EdgeAllPieces
-- statement:
--   A Lean-checked supporting component of the finite-height Riemann hypothesis and Chebyshev psi reduction for the b=23 Dusart Table 1 bound. Its declarations and hypotheses are stated exactly in the attached Lean source; this module alone does not assert the complete row estimate.
-- source:
--   Supporting arithmetic and analytic certificate for P. Dusart, Ramanujan J. 45 (2018), Table 1 and explicit psi bounds, pp. 233–235, DOI 10.1007/s11139-016-9839-4.

import Definitions.hex_3a.hex_ab.Def_row23_rh_supp_RH66388EdgePieceTransfer
import Definitions.hex_66.hex_e1.Def_row23_rh_supp_RH66388EdgePiece00
import Definitions.hex_7e.hex_37.Def_row23_rh_supp_RH66388EdgePiece01
import Definitions.hex_a0.hex_b6.Def_row23_rh_supp_RH66388EdgePiece02
import Definitions.hex_88.hex_2c.Def_row23_rh_supp_RH66388EdgePiece03
import Definitions.hex_11.hex_1c.Def_row23_rh_supp_RH66388EdgePiece04
import Definitions.hex_1e.hex_76.Def_row23_rh_supp_RH66388EdgePiece05
import Definitions.hex_22.hex_1c.Def_row23_rh_supp_RH66388EdgePiece06
import Definitions.hex_ed.hex_40.Def_row23_rh_supp_RH66388EdgePiece07
import Definitions.hex_04.hex_15.Def_row23_rh_supp_RH66388EdgePiece08
import Definitions.hex_67.hex_8a.Def_row23_rh_supp_RH66388EdgePiece09
import Definitions.hex_a0.hex_23.Def_row23_rh_supp_RH66388EdgePiece10
import Definitions.hex_9b.hex_7c.Def_row23_rh_supp_RH66388EdgePiece11
import Definitions.hex_c8.hex_9f.Def_row23_rh_supp_RH66388EdgePiece12
import Definitions.hex_74.hex_b2.Def_row23_rh_supp_RH66388EdgePiece13
import Definitions.hex_57.hex_81.Def_row23_rh_supp_RH66388EdgePiece14
import Definitions.hex_77.hex_33.Def_row23_rh_supp_RH66388EdgePiece15
import Definitions.hex_98.hex_aa.Def_row23_rh_supp_RH66388EdgePiece16
import Definitions.hex_a3.hex_c5.Def_row23_rh_supp_RH66388EdgePiece17
import Definitions.hex_fb.hex_c7.Def_row23_rh_supp_RH66388EdgePiece18
import Definitions.hex_40.hex_61.Def_row23_rh_supp_RH66388EdgePiece19
import Definitions.hex_2f.hex_aa.Def_row23_rh_supp_RH66388EdgePiece20
import Definitions.hex_14.hex_1b.Def_row23_rh_supp_RH66388EdgePiece21
import Definitions.hex_8f.hex_8f.Def_row23_rh_supp_RH66388EdgePiece22
import Definitions.hex_5c.hex_b0.Def_row23_rh_supp_RH66388EdgePiece23
import Definitions.hex_6e.hex_c3.Def_row23_rh_supp_RH66388EdgePiece24
import Definitions.hex_58.hex_3c.Def_row23_rh_supp_RH66388EdgePiece25
import Definitions.hex_4c.hex_7d.Def_row23_rh_supp_RH66388EdgePiece26
import Definitions.hex_f2.hex_e7.Def_row23_rh_supp_RH66388EdgePiece27
import Definitions.hex_9c.hex_e6.Def_row23_rh_supp_RH66388EdgePiece28
import Definitions.hex_da.hex_1a.Def_row23_rh_supp_RH66388EdgePiece29
import Definitions.hex_0e.hex_6f.Def_row23_rh_supp_RH66388EdgePiece30
import Definitions.hex_0e.hex_15.Def_row23_rh_supp_RH66388EdgePiece31
import Definitions.hex_25.hex_69.Def_row23_rh_supp_RH66388EdgePiece32
import Definitions.hex_13.hex_9e.Def_row23_rh_supp_RH66388EdgePiece33
import Definitions.hex_53.hex_3f.Def_row23_rh_supp_RH66388EdgePiece34
import Definitions.hex_65.hex_90.Def_row23_rh_supp_RH66388EdgePiece35
import Definitions.hex_b6.hex_58.Def_row23_rh_supp_RH66388EdgePiece36
import Definitions.hex_7d.hex_62.Def_row23_rh_supp_RH66388EdgePiece37
import Definitions.hex_ac.hex_a0.Def_row23_rh_supp_RH66388EdgePiece38
import Definitions.hex_f1.hex_1a.Def_row23_rh_supp_RH66388EdgePiece39
import Definitions.hex_07.hex_ef.Def_row23_rh_supp_RH66388EdgePiece40
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
noncomputable section
namespace RH66388Edge

theorem all_pieces_checked (j : Nat) (hj : j < withBoxes.m) :
    H11K.pieceJ withBoxes j = true := by
  have hm : withBoxes.m = 41 := rfl
  rw [hm] at hj
  apply pieceJ_of_checked j hj
  interval_cases j
  · exact piece00_checked
  · exact piece01_checked
  · exact piece02_checked
  · exact piece03_checked
  · exact piece04_checked
  · exact piece05_checked
  · exact piece06_checked
  · exact piece07_checked
  · exact piece08_checked
  · exact piece09_checked
  · exact piece10_checked
  · exact piece11_checked
  · exact piece12_checked
  · exact piece13_checked
  · exact piece14_checked
  · exact piece15_checked
  · exact piece16_checked
  · exact piece17_checked
  · exact piece18_checked
  · exact piece19_checked
  · exact piece20_checked
  · exact piece21_checked
  · exact piece22_checked
  · exact piece23_checked
  · exact piece24_checked
  · exact piece25_checked
  · exact piece26_checked
  · exact piece27_checked
  · exact piece28_checked
  · exact piece29_checked
  · exact piece30_checked
  · exact piece31_checked
  · exact piece32_checked
  · exact piece33_checked
  · exact piece34_checked
  · exact piece35_checked
  · exact piece36_checked
  · exact piece37_checked
  · exact piece38_checked
  · exact piece39_checked
  · exact piece40_checked
end RH66388Edge
#print axioms RH66388Edge.all_pieces_checked


