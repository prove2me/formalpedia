-- Prove2me | solution 1 for GlobalTheory.SuperconnLinear.superconn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:36:11.417961+00:00
-- url     : https://prove2.me/submissions/e054896f-0ca0-4a54-bf8a-39d00d27b873

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
import Theorems.hex_10.hex_c6.Thm_GlobalTheory_SuperconnLinear_wedge_add
import Theorems.hex_22.hex_25.Thm_GlobalTheory_SuperconnLinear_wedge_smul
import Theorems.hex_27.hex_a0.Thm_GlobalTheory_SuperconnLinear_contr_add
import Theorems.hex_11.hex_dc.Thm_GlobalTheory_SuperconnLinear_contr_smul
import Theorems.hex_35.hex_c2.Thm_GlobalTheory_SuperconnLinear_connForm_smul
import Theorems.hex_bf.hex_83.Thm_GlobalTheory_SuperconnLinear_d01_smul
import Theorems.hex_50.hex_fd.Thm_GlobalTheory_SuperconnLinear_connection_smul
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.mem_prodLpLattice



set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnLinear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
  (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
variable {F G : Pt E g → Ext (n + n + g)} {P : Pt E g}
namespace GlobalTheory.SuperconnLinear
theorem _root_.solution (u : ℝ) (hF : DifferentiableAt ℝ F P) (c : ℂ) :
    superconn τ h β u (fun Q => c • F Q) P = c • superconn τ h β u F P := by
  simp only [superconn, nablaE, dbarV, dbarAdj, connection_smul h hF, d01_smul hF, connForm_smul,
    wedge_add, contr_add, wedge_smul, contr_smul, smul_add, Finset.smul_sum, smul_neg, smul_comm c]
end GlobalTheory.SuperconnLinear
