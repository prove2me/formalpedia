-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_span_monomialValues_zero_6b33dba1caa6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:04:55.073747+00:00
-- url     : https://prove2.me/submissions/4a5e4f61-582b-4894-8466-2feeacf1a020

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_44.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Examples
import Definitions.hex_2c.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_HeightObjects
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Theorems.hex_18.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_monomialValues_zero_a00cab2fcc08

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
omit [Fintype ι] [DecidableEq ι]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution [Fintype ι] {Ω : Type} [Field Ω] (y : Coord n → Ω) :
    Submodule.span ℤ (Set.range fun _ : Fin (0 + 1) ↦ (1 : Ω)) =
      Submodule.span ℤ (monomialValues y 0) := by
  rw [monomialValues_zero, Set.range_const]
end GroundTheory.Heights₂.Heights
