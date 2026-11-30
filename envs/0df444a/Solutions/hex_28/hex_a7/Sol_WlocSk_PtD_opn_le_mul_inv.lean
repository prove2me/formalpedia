-- Prove2me | solution 1 for WlocSk.PtD.opn_le_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:20:13.502049+00:00
-- url     : https://prove2.me/submissions/7f0ba23a-a44c-4278-898c-8700ff4e592c

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
import Definitions.hex_e8.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_NilradicalHalfSumNonneg
import Theorems.hex_4b.hex_01.Thm_WlocSk_PtD_opn_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open WlocSk WlocSk.PtD
open WlocSk Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.L2.SG.WuDecay Formalism.L2.SG.SplitPrimeNormLemmas
variable {k r : ℕ}
attribute [local instance] WlocSk.PtD.instAlgCLM
attribute [local instance] WlocSk.PtD.instModCLM
namespace WlocSk.PtD
theorem _root_.solution (y : Mat k r) {t : Mat k r} (ht : t ∈ Gr k r) :
    opn y ≤ opn (y * t) * opn t⁻¹ := by
  have : y = y * t * t⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (gr_isUnit ht), Matrix.mul_one]
  calc opn y = opn (y * t * t⁻¹) := by rw [← this]
    _ ≤ _ := opn_mul _ _
end WlocSk.PtD
