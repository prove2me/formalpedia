-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_imPart_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:16:11.452217+00:00
-- url     : https://prove2.me/submissions/badd8139-a019-426a-a002-70a6444a1368

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn
import Theorems.hex_93.hex_11.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_ofReal
import Theorems.hex_b4.hex_a4.Thm_GlobalTheory_SuperconnSmooth_contDiffOn_im
import Theorems.hex_dc.hex_9e.Thm_GlobalTheory_SuperconnSmooth_imPart_inv
import Theorems.hex_24.hex_15.Thm_GlobalTheory_FlatSmooth_contDiffOn_inv_real


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ} [FiniteDimensional ℂ E]
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution (hτ : IsPeriodMap B τ) (i j : Fin g) :
    ContDiffOn ℝ ∞ (fun b => (imPart τ b)⁻¹ i j) B := by
  have hd : ∀ b ∈ B, ((τ b).map Complex.im).det ≠ 0 := fun b hb => (hτ.2.2 b hb).2.det_pos.ne'
  have h1 : ContDiffOn ℝ ∞ (fun b => ((τ b).map Complex.im)⁻¹ i j) B :=
    GlobalTheory.FlatSmooth.contDiffOn_inv_real (fun a c => contDiffOn_im hτ a c) hd i j
  refine (contDiffOn_ofReal h1).congr fun b hb => ?_
  rw [imPart_inv b (hd b hb)]
  rfl
end GlobalTheory.SuperconnSmooth
