-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fct_int_dk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:57:20.747976+00:00
-- url     : https://prove2.me/submissions/2ac280a1-61a7-4787-b755-80beea6f6a10

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : S7.KG ε → E) :
    ∫ k, f k ∂(dk ε) = ((S7.muK ε Set.univ).toReal)⁻¹ • ∫ k, f k ∂(S7.muK ε) := by
  rw [dk, integral_smul_measure, ENNReal.toReal_inv]
end ReciprocityTheory.ChartRestriction.DS
