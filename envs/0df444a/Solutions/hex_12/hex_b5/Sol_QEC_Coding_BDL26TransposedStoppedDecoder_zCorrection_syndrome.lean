-- Prove2me | solution 1 for QEC.Coding.BDL26TransposedStoppedDecoder.zCorrection_syndrome
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T17:26:47.603845+00:00
-- url     : https://prove2.me/submissions/1cd49556-e684-4040-9cef-c3fb9060c440

import Definitions.hex_f9.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Base
import Definitions.hex_d7.hex_66.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_History
import Definitions.hex_28.hex_2f.Def_QEC_Coding_CSS_DaviesLocality
import Definitions.hex_81.hex_c3.Def_QEC_Coding_CSS_Distance
import Definitions.hex_ec.hex_e8.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder
import Theorems.hex_f1.hex_27.Thm_QEC_Coding_BDL26TransposedStoppedDecoder_dualHistory_syndrome
import Theorems.hex_ff.hex_4c.Thm_QEC_Coding_BDL26TransposedStoppedDecoder_dual_coboundary1_xSyndrome
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm


set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26IndexedDecoder BDL26RZMap1CoordinateBridge MultiscaleDecoder
open PauliSymplectic BDL26CSSHamiltonian
open scoped Classical BigOperators
namespace QEC.Coding.BDL26TransposedStoppedDecoder
theorem _root_.solution (S : OddScale) (n : Nat) (v : ZSyndromeDomain S n) :
    xSyndrome S (n + 2) (zCorrection S n v) = v.val := by
  unfold zCorrection
  have h := dualHistory_syndrome S n
    (⟨v.val,by
      change v.val ∈ LinearMap.range
        ((dualFamily S (n + 2)).coboundary1 (TopIndex (n + 2)))
      obtain ⟨w,hw⟩ := v.property
      exact ⟨w,((LinearMap.congr_fun
        (dualFamily_coboundary1 S (n + 2) (TopIndex (n + 2))) w).trans
        (LinearMap.congr_fun (dual_coboundary1_xSyndrome S (n + 2)) w)).trans hw⟩⟩)
  exact ((LinearMap.congr_fun
    (dualFamily_coboundary1 S (n + 2) (TopIndex (n + 2))) _).trans
    (LinearMap.congr_fun (dual_coboundary1_xSyndrome S (n + 2)) _)).symm.trans h
end QEC.Coding.BDL26TransposedStoppedDecoder
