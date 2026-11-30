-- Prove2me | solution 1 for GroundTheory.Global.existsUnique_mul_mem_preimage_normOneFundamentalDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:48:10.797128+00:00
-- url     : https://prove2.me/submissions/208ec705-d416-4240-8bb1-9e277ee32e6a

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_d8.hex_da.Thm_GroundTheory_Global_existsUnique_mul_mem_normOneFundamentalDomain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution (v u : normOneSubgroup K) :
    ∃! ξ : Kˣ, u * diagonalToNormOne K ξ ∈ (v * ·) ⁻¹' normOneFundamentalDomain K := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_mul_mem_normOneFundamentalDomain K (v * u)
  refine ⟨η, ?_, fun ξ hξ ↦ huniq _ ?_⟩
  · show v * (u * diagonalToNormOne K η) ∈ normOneFundamentalDomain K
    rwa [← mul_assoc]
  · change v * (u * diagonalToNormOne K ξ) ∈ normOneFundamentalDomain K at hξ
    show v * u * diagonalToNormOne K ξ ∈ normOneFundamentalDomain K
    rwa [← mul_assoc] at hξ
end GroundTheory.Global
