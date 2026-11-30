-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap.conj_closedEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:42:06.762282+00:00
-- url     : https://prove2.me/submissions/be6e9601-d24b-4532-b1aa-0cc193a83ecc

import Definitions.hex_84.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ClosedSubgroupsStatement
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Definitions.hex_cf.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_HaarMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Formalism.QuantumDeterminants
open ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap
theorem _root_.solution (P : Mat k r) (hP : IsUnit P.det) :
    IsClosedEmbedding (fun x : Mat k r => ((P⁻¹ * x * P : Mat k r) : Mt k r)) := by
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hc1 : Continuous (fun x : Mat k r => ((P⁻¹ * x * P : Mat k r) : Mt k r)) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hc2 : Continuous (fun y : Mt k r => ((P * (show Mat k r from y) * P⁻¹ : Mat k r) : Mat k r)) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  let e : Mat k r ≃ Mt k r :=
    { toFun := fun x => ((P⁻¹ * x * P : Mat k r) : Mt k r)
      invFun := fun y => ((P * (show Mat k r from y) * P⁻¹ : Mat k r) : Mat k r)
      left_inv := fun x => by
        show P * (P⁻¹ * x * P) * P⁻¹ = x
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
      right_inv := fun y => by
        show P⁻¹ * (P * (show Mat k r from y) * P⁻¹) * P = (show Mat k r from y)
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h2, Matrix.one_mul, Matrix.mul_assoc, h2, Matrix.mul_one] }
  exact (Homeomorph.mk e hc1 hc2).isClosedEmbedding
end ReciprocityTheory.ChartRestriction.DS.Lap.ConjugationHaarMap
