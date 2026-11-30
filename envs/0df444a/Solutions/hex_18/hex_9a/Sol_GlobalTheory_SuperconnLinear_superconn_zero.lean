-- Prove2me | solution 1 for GlobalTheory.SuperconnLinear.superconn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:51.866986+00:00
-- url     : https://prove2.me/submissions/9d167142-e6c3-4325-ba3b-e4abf34b5d62

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
import Theorems.hex_22.hex_25.Thm_GlobalTheory_SuperconnLinear_wedge_smul
import Theorems.hex_11.hex_dc.Thm_GlobalTheory_SuperconnLinear_contr_smul
import Theorems.hex_35.hex_c2.Thm_GlobalTheory_SuperconnLinear_connForm_smul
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
theorem _root_.solution (u : ℝ) (P : Pt E g) :
    superconn τ h β u (fun _ => (0 : Ext (n + n + g))) P = 0 := by
  have w0 : ∀ {m : ℕ} (i : Fin m), wedge i (0 : Ext m) = 0 := fun i => by
    simpa using wedge_smul i 0 0
  have c0 : ∀ {m : ℕ} (i : Fin m), contr i (0 : Ext m) = 0 := fun i => by
    simpa using contr_smul i 0 0
  have f0 : ∀ b v, connForm (n := n) τ b v 0 = 0 := fun b v => by
    simpa using connForm_smul τ b v 0 0
  simp [superconn, nablaE, pointDifference, dbarV, dbarAdj, d10, d01, w0, c0, f0]
end GlobalTheory.SuperconnLinear
