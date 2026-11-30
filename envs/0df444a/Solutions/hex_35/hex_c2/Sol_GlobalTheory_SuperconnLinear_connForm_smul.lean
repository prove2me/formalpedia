-- Prove2me | solution 1 for GlobalTheory.SuperconnLinear.connForm_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:28.680797+00:00
-- url     : https://prove2.me/submissions/48c6c2fc-1fb4-44c0-8764-819f9ba25cf2

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_2f.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFinsetLinear
import Theorems.hex_22.hex_25.Thm_GlobalTheory_SuperconnLinear_wedge_smul
import Theorems.hex_11.hex_dc.Thm_GlobalTheory_SuperconnLinear_contr_smul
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
namespace GlobalTheory.SuperconnLinear
theorem _root_.solution (b v : E) (c : ℂ) (w : Ext (n + n + g)) :
    connForm (n := n) τ b v (c • w) = c • connForm τ b v w := by
  simp [connForm, contr_smul, wedge_smul, Finset.smul_sum, smul_comm c]
end GlobalTheory.SuperconnLinear
