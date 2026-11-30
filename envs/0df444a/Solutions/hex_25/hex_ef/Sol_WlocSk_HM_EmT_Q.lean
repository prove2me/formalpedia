-- Prove2me | solution 1 for WlocSk.HM.EmT_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:34:32.061142+00:00
-- url     : https://prove2.me/submissions/c0baff42-4a64-49ac-92ab-bb04a9b7d751

import Definitions.hex_a8.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_InstLocallyCompactSpace
import Definitions.hex_4a.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NotMidCases
import Theorems.hex_d0.hex_b9.Thm_WlocSk_HM_EmT_Em
import Theorems.hex_9c.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x3_EmT_Em


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Topology
open scoped ComplexConjugate ENNReal NNReal
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution : (Em k r)ᵀ * (1 - Em k r * (Em k r)ᵀ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, EmT_Em, Matrix.one_mul, sub_self]
end WlocSk.HM
