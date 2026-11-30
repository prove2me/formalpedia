-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.commOp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:16.112247+00:00
-- url     : https://prove2.me/submissions/70d4b3ce-86e2-45f5-804f-399602ee5276

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_8a.hex_d2.Thm_GlobalTheory_TorsionForm_FibreSq_dholo_half
import Theorems.hex_25.hex_43.Thm_GlobalTheory_TorsionForm_FibreSq_dbar_half
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (β : Fin n → E) (u : ℝ) (ρ : Pt E g → ℂ)
    (P : Pt E g) (w : Ext (n + n + g)) :
    Gauge.commOp τ β u ρ P w = foComm (scC n τ u) (scE n g) (scV τ β) ρ P w := by
  simp only [Gauge.commOp, foComm, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    scC, scE, scV, dholo_half, dbar_half, wedgeL_apply, contrL_apply, Bool.false_eq_true, if_true, if_false,
    smul_eq_mul, smul_add, smul_neg, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by module
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by module
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module
end GlobalTheory.TorsionForm.FibreSq
