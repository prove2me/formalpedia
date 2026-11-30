-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.posDef_of_sphere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:05:02.684812+00:00
-- url     : https://prove2.me/submissions/f3ffc804-ddc2-4805-881a-d8b23b9a568f

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_b7.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_PosDefOfSphere

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL Filter Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    (h : ∀ v : Fin N → ℂ, ‖v‖ = 1 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re) : M.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hM, fun x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx' : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set u : Fin N → ℂ := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hr.ne']
  have key : star x ⬝ᵥ (M *ᵥ x) = ((‖x‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (M *ᵥ u)) := by
    rw [hu, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    field_simp
  rw [RCLike.pos_iff]
  refine ⟨?_, hM.im_star_dotProduct_mulVec_self x⟩
  rw [key]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  exact mul_pos (by positivity) (h u hu1)
end PositivityTheory.KB.WhittakerCocycle
