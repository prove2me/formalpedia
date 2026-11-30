-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.DivId.differentiableAt_d01
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:24:37.669035+00:00
-- url     : https://prove2.me/submissions/3bbc3c4e-b7f3-4408-afb3-f1c567f96c38

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_65.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10OfRealEqMulLog
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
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
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.DivId
namespace GlobalTheory.TorsionForm.FlatAcyc.DivId
theorem _root_.solution {g : ℕ} {u : (Fin g → ℂ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (v z : Fin g → ℂ) : DifferentiableAt ℝ (fun z' => d01 u z' v) z := by
  have h := (contDiff_infty_iff_fderiv.1 hu).2
  have h1 : ∀ w : Fin g → ℂ, DifferentiableAt ℝ (fun z' => fderiv ℝ u z' w) z := fun w =>
    ((h.clm_apply contDiff_const).differentiable (by simp)) z
  simp only [d01, smul_eq_mul]
  exact ((h1 _).add ((h1 _).const_mul _)).const_mul _
end GlobalTheory.TorsionForm.FlatAcyc.DivId
