-- Prove2me | solution 1 for GlobalTheory.InterpDiff.form_conn_interp_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:19:56.254605+00:00
-- url     : https://prove2.me/submissions/94e193c1-71f5-4618-b435-967f849a46b9

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_fb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolatedConnectionDifference
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_InterpDiff_mdel_interp
import Theorems.hex_ae.hex_7d.Thm_GlobalTheory_InterpDiff_form_conn_mulVec
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.InterpDiff
namespace GlobalTheory.InterpDiff
theorem _root_.solution : ∀ {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq n] {H₀ H : (ι → ℂ) → Matrix n n ℂ} {s : (ι → ℂ) → ℝ} {z : ι → ℂ}, MContDiffAt 1 H₀ z → MContDiffAt 1 H z → DifferentiableAt ℝ s z → IsUnit (H₀ z).det → IsUnit (H z).det → IsUnit (interp H₀ H s z).det → ∀ (ξ : ι → ℂ) (v w : n → ℂ), form (interp H₀ H s z) ((conn (interp H₀ H s) z ξ - conn H₀ z ξ) *ᵥ v) w = (s z : ℂ) * form (H z) ((conn H z ξ - conn H₀ z ξ) *ᵥ v) w + GlobalTheory.del (fun x => (s x : ℂ)) z ξ * (form (H z) v w - form (H₀ z) v w) := by
  intro ι n _ _ _ H₀ H s z h0 h1 hs u0 u1 u ξ v w
  have e1 := form_conn_mulVec u ξ v w
  have e2 := form_conn_mulVec u0 ξ v w
  have e3 := form_conn_mulVec u1 ξ v w
  rw [mdel_interp h0 h1 hs] at e1
  simp only [form, Matrix.sub_mulVec, sub_dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at e1 e2 e3 ⊢
  rw [e1]
  simp only [interp, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  push_cast
  linear_combination (s z - 1) * e2 - (s z) * e3
end GlobalTheory.InterpDiff
