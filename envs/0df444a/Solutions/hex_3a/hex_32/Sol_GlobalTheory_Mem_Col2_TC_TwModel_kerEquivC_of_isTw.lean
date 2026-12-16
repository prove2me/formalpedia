-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.TwModel.kerEquivC_of_isTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:56.202858+00:00
-- url     : https://prove2.me/submissions/4aeaa299-74f4-4bc5-beaf-61ecd13a5b24

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_71.hex_28.Thm_Formalism_L2_Col_kerEquivC_tw
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_b2.hex_3c.Thm_GlobalTheory_CharValCompare_T_mem
import Theorems.hex_4a.hex_09.Thm_GlobalTheory_KerT_Hyp_T_mem
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_KerT_Hyp_g_mem
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5b.hex_6a.Thm_GlobalTheory_Mem_Col2_TC_IsTw_deep
import Theorems.hex_15.hex_e3.Thm_GlobalTheory_Mem_Col2_TC_IsTw_idx_eq
import Theorems.hex_f4.hex_c2.Thm_GlobalTheory_Mem_Col2_TC_Q_notMem_of_ok
import Theorems.hex_ae.hex_38.Thm_GlobalTheory_Mem_Col2_TC_degOne_of_ok
import Theorems.hex_7a.hex_11.Thm_GlobalTheory_Mem_Col2_TC_isTw_iff_canon_eq
import Theorems.hex_a1.hex_80.Thm_GlobalTheory_Mem_Col2_TC_qOf_mod_four
import Theorems.hex_56.hex_7d.Thm_GlobalTheory_Mem_Col2_TC_root_of_ok
import Theorems.hex_37.hex_3e.Thm_GlobalTheory_Mem_Col2_TC_sqrt_of_ok
import Theorems.hex_76.hex_3a.Thm_GlobalTheory_Mem_Col2_TC_val_of_ok
import Theorems.hex_b8.hex_81.Thm_GlobalTheory_Mem_DuInt_idx_eq
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_76.hex_b2.Thm_GlobalTheory_TrueChars_idx_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.Mem.Col2.TC.TwModel
theorem _root_.solution {B : Base} {X : PreX B.toPre} {I : TC B X} (ht : I.IsTw) (h : I.Ok)
    (W : Wts B.fields (B.primes X).Word B.R) (a : I.ι) (u : B.Word)
    (hOk : ChTh.Ok (Ch := I.Ch) (I.cst a) (chTh W I.Ch I.sel (I.tup a) (I.cst a) I.A u (B.R.m - 2)))
    (b : (I.idx a).β (B.R.m - 2 + 1))
    (hY : YbHyp (R := B.R) I.sel (I.tup a) (I.cst a) (I.idx a) u (B.R.m - 2) b) :
    KerEquivC W I.Ch I.sel (I.tup a) (I.cst a) (I.idx a) I.A u (B.R.m - 2) b hY (rPsymF I.Ch) := by
  have hD := ht.deep
  have e := isTw_iff_canon_eq.1 ht
  revert hOk b hY
  rw [ht.idx_eq a, ht.cst_eq a]
  intro hOk b hY
  exact kerEquivC_tw W I.Ch I.sel (I.tup a) I.A u (base_fields_primes_ok B X).1 (base_fields_primes_ok B X).2.1 h.ch_ok
    (qOf_mod_four B X) I.glob h.ch_tied h.weil (val_of_ok h) h.hm (Q_notMem_of_ok h a) (fun P _ => degOne_of_ok h a P)
    (root_of_ok h hD a) (fun P _ => sqrt_of_ok h a P) (fun P _ => (h.idx_ok a).xiUnitAtPrime P) h.sel_ok h.g_mem (h.T_mem u) hOk b hY
end GlobalTheory.Mem.Col2.TC.TwModel
