-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_mCoordIdeal_wholePoint_a4938a3c5b51
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:20:57.09698+00:00
-- url     : https://prove2.me/submissions/ee9b61c6-9693-4ff7-845a-4748c278f62e

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_44.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Examples
import Definitions.hex_2c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightObjects
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Theorems.hex_51.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_aeval_of_hom_cce1d9985939
import Theorems.hex_2c.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_mCoordIdeal_of_aeval_injective_ed8b4f0c8ad6
import Theorems.hex_1f.hex_68.Thm_P2M_GroundTheory_Heights__Heights_ArithVariety_whole_mkF_injective_f0f5f10d0d70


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable (n)
omit [Fintype ι]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution :
    Geo.mCoordIdeal (ι := blockIdx n) (wholePoint n) = ⊥ :=
  mCoordIdeal_of_aeval_injective n _ fun f g h ↦ by
    have hf := aeval_of_hom n (ArithVariety.whole n).mkF f
    have hg := aeval_of_hom n (ArithVariety.whole n).mkF g
    exact ArithVariety.whole_mkF_injective n (hf.symm.trans (h.trans hg))
end GroundTheory.Heights₂.Heights
