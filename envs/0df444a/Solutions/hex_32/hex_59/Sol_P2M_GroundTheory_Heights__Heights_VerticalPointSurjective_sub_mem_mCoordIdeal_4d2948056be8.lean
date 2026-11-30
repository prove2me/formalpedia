-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_sub_mem_mCoordIdeal_4d2948056be8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:16.620591+00:00
-- url     : https://prove2.me/submissions/51aaaa49-c655-4f0a-8f66-bf4b6dea3576

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_53.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointSurj
import Theorems.hex_35.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointSurjective_mem_mCoordIdeal_iff_1c5e13ad9b82
import Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_sub_b34a72b8a17a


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
theorem _root_.solution {Ω : Type} [Field Ω] (y : (Σ _ : Unit, T) → Ω)
    {f g : MRing (fun _ : Unit => T)} {d : ℕ} (hf : IsMultiHomog f (fun _ => d))
    (hg : IsMultiHomog g (fun _ => d)) (h : aeval y f = aeval y g) : f - g ∈ mCoordIdeal y := by
  rw [mem_mCoordIdeal_iff y (HilbertSamuel.SectionBounded.homog_sub hf hg), map_sub, h, sub_self]
end GroundTheory.Heights₂.Heights.VerticalPointSurjective
