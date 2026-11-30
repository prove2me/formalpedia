-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_finrank_gradedPiece_eq_674d01b78306
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:46:25.626363+00:00
-- url     : https://prove2.me/submissions/40948230-4330-4405-bcac-d21ff920b609

import Mathlib
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_a9.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_IntNumOffBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial Filter GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type*} [DecidableEq K] {ι : K → Type*}
variable [Fintype K] [∀ k, Fintype (ι k)]
omit [Fintype K] [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {P₁ P₂ : Ideal (MvPolynomial (Σ k, ι k) ℂ)} (m : K → ℕ)
    (h : ∀ f ∈ weightedHomogeneousSubmodule ℂ (blockWeight ι) m, f ∈ P₁ ↔ f ∈ P₂) :
    Module.finrank ℂ (gradedPiece P₁ m) = Module.finrank ℂ (gradedPiece P₂ m) := by
  set W := weightedHomogeneousSubmodule ℂ (blockWeight ι) m
  let f₁ := (Ideal.Quotient.mkₐ ℂ P₁).toLinearMap ∘ₗ W.subtype
  let f₂ := (Ideal.Quotient.mkₐ ℂ P₂).toLinearMap ∘ₗ W.subtype
  have hr₁ : LinearMap.range f₁ = gradedPiece P₁ m := by
    simp only [f₁, LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hr₂ : LinearMap.range f₂ = gradedPiece P₂ m := by
    simp only [f₂, LinearMap.range_comp, Submodule.range_subtype]
    rfl
  have hk : LinearMap.ker f₁ = LinearMap.ker f₂ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, f₁, f₂, LinearMap.comp_apply, Submodule.subtype_apply,
      AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact h x hx
  rw [← hr₁, ← hr₂]
  exact ((f₁.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
    f₂.quotKerEquivRange).finrank_eq
end GroundTheory.Heights₂.Heights.HilbertSamuel
