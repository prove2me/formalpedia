-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_ratio_of_homog_457edb7b0a45
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:20.275853+00:00
-- url     : https://prove2.me/submissions/8e122e08-ba70-4f37-a2cd-5466749ab7a3

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
import Theorems.hex_80.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_aeval_smul_of_homog_bc052f8e3b71

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.VerticalPointSurjective
variable {T : Type} [Fintype T]
variable {K' : Type} [Field K']
namespace GroundTheory.Heights₂.Heights.VerticalPointSurjective
theorem _root_.solution (y : (Σ _ : Unit, T) → K') (t : T) {g : MRing (fun _ : Unit => T)}
    {d : ℕ} (hg : IsMultiHomog g (fun _ => d)) :
    aeval (fun p => y p / y ⟨(), t⟩) g = aeval y g / y ⟨(), t⟩ ^ d := by
  have h := aeval_smul_of_homog hg (y ⟨(), t⟩)⁻¹ y
  rw [show (fun p => y p / y ⟨(), t⟩) = fun p => (y ⟨(), t⟩)⁻¹ * y p from
    funext fun p => by rw [div_eq_inv_mul], h, inv_pow, div_eq_inv_mul]
end GroundTheory.Heights₂.Heights.VerticalPointSurjective
