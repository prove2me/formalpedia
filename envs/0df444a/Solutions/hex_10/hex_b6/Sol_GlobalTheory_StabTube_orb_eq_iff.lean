-- Prove2me | solution 1 for GlobalTheory.StabTube.orb_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:31:16.044104+00:00
-- url     : https://prove2.me/submissions/3de56577-6b3c-47c5-bb8f-afb9a570f05e

import Mathlib
import Definitions.hex_c6.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushCut
import Definitions.hex_21.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushE
import Definitions.hex_a8.hex_fb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_OrbitPushI
import Definitions.hex_a7.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PhiDiff
import Definitions.hex_db.hex_56.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_PolarDec
import Definitions.hex_6b.hex_0d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedLimitGauge_TBallMeas
import Definitions.hex_4f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChart
import Definitions.hex_c2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LieAlgebraBesselModelMiddleUnitaryEntries
import Definitions.hex_3e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerTubeGaugeMassAsymptotic
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_39.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx8_mulVec_bvec
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec
import Theorems.hex_11.hex_94.Thm_PI_RhsWLim_W_MB_mulVec_bvec
import Theorems.hex_bd.hex_1b.Thm_PI_RhsWLim_W_mulVec_base
import Theorems.hex_ac.hex_99.Thm_PI_RhsWLim_W_op_uwb_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
open PI.RhsWLim PI.RhsWLim.W
open GlobalTheory GlobalTheory.StabTube
variable {k r : ℕ}
namespace GlobalTheory.StabTube
theorem _root_.solution {T' : ℝ} (hT : 0 < T') {g g' : Mat k r} (hg : g ∈ UWb k r) (hg' : g' ∈ UWb k r) :
    opCo k r (g *ᵥ opBase k r T') = opCo k r (g' *ᵥ opBase k r T') ↔ g *ᵥ wLast k r = g' *ᵥ wLast k r := by
  have hs : (Real.sqrt T' : ℂ) ≠ 0 := by rw [Complex.ofReal_ne_zero]; positivity
  constructor
  · intro h
    funext i
    rw [wLast, MB.mulVec_bvec, MB.mulVec_bvec]
    by_cases hi : MB.mid k r i
    · refine mul_left_cancel₀ hs ?_
      rw [← mulVec_base, ← mulVec_base]
      rcases mid_cases hi with ⟨a, rfl⟩ | rfl
      · exact congrFun (congrArg Prod.fst h) a
      · exact congrArg Prod.snd h
    · rw [op_uwb_row hg i _ hi, op_uwb_row hg' i _ hi]
  · intro h
    rw [opBase, Matrix.mulVec_smul, Matrix.mulVec_smul, h]
end GlobalTheory.StabTube
