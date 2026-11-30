-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.fderiv_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:10.23972+00:00
-- url     : https://prove2.me/submissions/e0c20db0-38a7-43d8-a947-5c3a1876d844

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
omit [FiniteDimensional ℂ E]
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B) (y : Fl g) (v : E) (k : Fin g) :
    fderiv ℂ (fun b => per (τ b) y) b v k =
      ∑ i, (y (Sum.inl i) : ℂ) * fderiv ℂ (fun b => τ b i k) b v := by
  have hd : ∀ i k, HasFDerivAt (fun b => τ b i k) (fderiv ℂ (fun b => τ b i k) b) b := fun i k =>
    ((hτ.2.1 i k).differentiableAt (hτ.1.mem_nhds hb)).hasFDerivAt
  have h1 : HasFDerivAt (fun b => per (τ b) y) (ContinuousLinearMap.pi fun k =>
      ∑ i, (y (Sum.inl i) : ℂ) • fderiv ℂ (fun b => τ b i k) b) b := by
    refine hasFDerivAt_pi.2 fun k => ?_
    simp only [per, Pi.add_apply, Matrix.vecMul, dotProduct]
    exact (HasFDerivAt.fun_sum fun i _ => (hd i k).const_mul _).add_const _
  rw [h1.fderiv]
  simp
end GlobalTheory.SuperconnSmooth
