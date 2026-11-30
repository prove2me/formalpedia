-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Odd.nab10_wedge_eq_wedge_nab10
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:46.085483+00:00
-- url     : https://prove2.me/submissions/799a3a10-a90c-4882-8568-6d18089cc28d

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_d6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnWedgeAnticomm
import Theorems.hex_59.hex_06.Thm_GlobalTheory_TorsionForm_Odd_dz_wedge_comm
import Theorems.hex_ae.hex_14.Thm_GlobalTheory_TorsionForm_contrL_apply
import Theorems.hex_7c.hex_7a.Thm_GlobalTheory_TorsionForm_wedgeL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.contrL_apply
attribute [local simp] GlobalTheory.TorsionForm.wedgeL_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Odd
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
namespace GlobalTheory.TorsionForm.Odd
theorem _root_.solution (h : Pt E g → ℝ) (k : Fin (n + n + g)) {σ : Pt E g → Ext (n + n + g)}
    {P : Pt E g} (hσ : DifferentiableAt ℝ σ P) (v : Pt E g) :
    pointDifference h (fun Q => wedge k (σ Q)) P v = wedge k (pointDifference h σ P v) := by
  simp only [pointDifference, dz_wedge_comm k hσ, wedge_add, wedge_smul]
end GlobalTheory.TorsionForm.Odd
