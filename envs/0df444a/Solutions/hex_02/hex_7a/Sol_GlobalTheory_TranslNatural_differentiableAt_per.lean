-- Prove2me | solution 1 for GlobalTheory.TranslNatural.differentiableAt_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:01:13.851409+00:00
-- url     : https://prove2.me/submissions/b3777ad6-4166-4228-898a-b021b4cfb03f

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm
import Definitions.hex_24.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnCompPeriodTranslation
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TranslNatural
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.TranslNatural
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) (y : Fl g) {b : E} (hb : b ∈ B) :
    DifferentiableAt ℂ (fun b => per (τ b) y) b := by
  have : DifferentiableOn ℂ (fun b => per (τ b) y) B := by
    rw [differentiableOn_pi]
    intro i
    simp only [per, Matrix.vecMul, dotProduct, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (hτ.2.1 j i).const_mul _).add_const _
  exact this.differentiableAt (hτ.1.mem_nhds hb)
end GlobalTheory.TranslNatural
