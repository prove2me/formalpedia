-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.Cross.d01_const_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:29.982361+00:00
-- url     : https://prove2.me/submissions/58613f53-4490-4803-b925-dadbba267aed

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_fb.hex_18.Thm_GlobalTheory_TorsionForm_FlatAcyc_d01_smul
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross
namespace GlobalTheory.TorsionForm.FlatAcyc.Cross
theorem _root_.solution {g m : ℕ} (c : ℂ) {F : (Fin g → ℂ) → Ext m} {z : Fin g → ℂ}
    (hF : DifferentiableAt ℝ F z) (v : Fin g → ℂ) :
    d01 (fun z' => c • F z') z v = c • d01 F z v := by
  rw [d01_smul (φ := fun _ => c) (differentiableAt_const c) hF]
  simp [d01]
end GlobalTheory.TorsionForm.FlatAcyc.Cross
