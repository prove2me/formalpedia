-- Prove2me | solution 1 for GlobalTheory.ThetaLatImage.La_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:59:39.202984+00:00
-- url     : https://prove2.me/submissions/48ae898d-ad92-4d2f-8690-4e6732467310

import Mathlib
import Definitions.hex_0f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HESmulRight
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_38.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeImageRationalHomLattice
import Theorems.hex_be.hex_18.Thm_GlobalTheory_ThetaLatImage_pt_zero
import Theorems.hex_2f.hex_b2.Thm_GlobalTheory_ThetaLatImage_pt_add
import Theorems.hex_0f.hex_a9.Thm_GlobalTheory_ThetaLatImage_pt_neg
import Theorems.hex_15.hex_a7.Thm_GlobalTheory_ThetaLatImage_pt_smulK
import Theorems.hex_5e.hex_2c.Thm_GlobalTheory_ThetaLatImage_smul_mem_RL
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.InertSign
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaLatImage
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
namespace GlobalTheory.ThetaLatImage
theorem _root_.solution {L : Lat D N} {L' : Lat D N'} {x : VC D N N'} (hx : x ∈ La D (tor0 D cc δ) L L') :
    ∃ z ∈ RL D cc L L', x = pt D (tor0 D cc δ) δ z := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, A, hA, rfl⟩ := hx
    change w ∈ lamOf D cc δ at hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨c, hc, rfl⟩ := hw
      exact ⟨_, smul_mem_RL hc hA, pt_smulK _ _⟩
    | zero => exact ⟨0, Submodule.zero_mem _, by rw [zero_smul, pt_zero]⟩
    | add w w' _ _ h h' =>
      obtain ⟨z, hz, e⟩ := h
      obtain ⟨z', hz', e'⟩ := h'
      exact ⟨z + z', Submodule.add_mem _ hz hz', by rw [add_smul, e, e', pt_add]⟩
    | neg w _ h =>
      obtain ⟨z, hz, e⟩ := h
      exact ⟨-z, Submodule.neg_mem _ hz, by rw [neg_smul, e, pt_neg]⟩
  | zero => exact ⟨0, Submodule.zero_mem _, pt_zero.symm⟩
  | add w w' _ _ h h' =>
    obtain ⟨z, hz, e⟩ := h
    obtain ⟨z', hz', e'⟩ := h'
    exact ⟨z + z', Submodule.add_mem _ hz hz', by rw [e, e', pt_add]⟩
  | neg w _ h =>
    obtain ⟨z, hz, e⟩ := h
    exact ⟨-z, Submodule.neg_mem _ hz, by rw [e, pt_neg]⟩
end GlobalTheory.ThetaLatImage
