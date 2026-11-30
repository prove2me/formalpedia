-- Prove2me | solution 1 for GroundTheory.Global.thetaIntegrand_mul_diagonalToNormOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:55:08.836211+00:00
-- url     : https://prove2.me/submissions/1fdfdaa1-ca65-40b4-a695-29c14494ad69

import Mathlib
import Definitions.hex_3c.hex_7b.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaSplit
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_54.hex_8d.Def_GroundTheory_GlobalFields_TateThesis_TateTheta
import Theorems.hex_82.hex_e6.Thm_GroundTheory_Global_adelicTheta_diagonal_mul
import Theorems.hex_ca.hex_a3.Thm_GroundTheory_Global_toIdele_mul_diagonalToNormOne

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
theorem _root_.solution (w : InfinitePlace K) (F : 𝔸[K] → ℂ)
    (χ : HeckeCharacter K) (t : {r : ℝ // 0 < r}) (ξ : Kˣ) (u : normOneSubgroup K) :
    thetaIntegrand w F χ t (u * diagonalToNormOne K ξ) = thetaIntegrand w F χ t u := by
  unfold thetaIntegrand
  rw [toIdele_mul_diagonalToNormOne]
  congr 1
  rw [Subgroup.coe_mul, coe_diagonalToNormOne, ← mul_assoc, mul_comm _ (diagonal K ξ)]
  exact adelicTheta_diagonal_mul F ξ _
end GroundTheory.Global
