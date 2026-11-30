-- Prove2me | solution 1 for GlobalTheory.SnMass.RootUniq.conc_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:10.731003+00:00
-- url     : https://prove2.me/submissions/859e6b1e-fc1f-41df-98d8-d4c3c1e4b898

import Mathlib
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_72.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootMeasureTransportDoubleCoset
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_76.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselRootMeasureIndependentOfChoices
import Theorems.hex_57.hex_5a.Thm_P2M_GlobalTheory_SnMass_RootUniq_conj_mem__7ddb01f98014
import Theorems.hex_03.hex_4f.Thm_GlobalTheory_Amp_RootMove_continuous_lr
import Theorems.hex_77.hex_81.Thm_GlobalTheory_Amp_RootMove_measurableSet_notR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp.RootMove
open scoped ENNReal
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.RootUniq
variable {k r : ℕ}
namespace GlobalTheory.SnMass.RootUniq
theorem _root_.solution {P Q g : Mat k r} (hP : P ∈ Nset k r) (hQ : Q ∈ Nset k r) {μ : Measure (Mt k r)}
    (h0 : μ {x | Matrix.of x ∉ Rset k r g} = 0) :
    (μ.map (lr P⁻¹ P)) {x | Matrix.of x ∉ Rset k r (Q * g * P)} = 0 := by
  rw [Measure.map_apply (continuous_lr _ _).measurable (measurableSet_notR _)]
  exact measure_mono_null (fun x hx hx' => hx (conj_mem' hP hQ hx')) h0
end GlobalTheory.SnMass.RootUniq
