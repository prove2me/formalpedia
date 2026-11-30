-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurableSet_stepLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:01:24.91114+00:00
-- url     : https://prove2.me/submissions/6e2366e0-fe4f-4c14-862b-1b1a2c7541d1

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_f1.hex_74.Thm_GlobalTheory_FlagMeas_measurable_largest
import Theorems.hex_5c.hex_29.Thm_GlobalTheory_FlagMeas_lam_fg
import Theorems.hex_64.hex_9b.Thm_GlobalTheory_FlagMeas_measurableSet_le_lam
import Theorems.hex_6b.hex_23.Thm_GlobalTheory_FlagMeas_measurableSet_sSup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (g : I.GA → ℝ) (hg : Measurable g)
    (S : Submodule (𝓞 I.E) (Fin I.n → I.E)) : MeasurableSet {x | S = stepLe I x (g x)} := by
  refine measurableSet_sSup I
    (fun x N => N ≤ lamX I x ∧ N ≠ ⊥ ∧ largestSize (bas I) (frm I x) N ≤ g x)
    (fun x N h => Submodule.FG.of_le (lam_fg I x) h.1) (fun N hN => ?_) S
  by_cases h0 : N = ⊥
  · have e : {x : I.GA | N ≤ lamX I x ∧ N ≠ ⊥ ∧ largestSize (bas I) (frm I x) N ≤ g x} = ∅ := by
      ext x
      exact ⟨fun hx => (hx.2.1 h0).elim, fun hx => hx.elim⟩
    rw [e]
    exact MeasurableSet.empty
  · exact (measurableSet_le_lam I N).inter ((MeasurableSet.const (N ≠ ⊥)).inter
      (measurableSet_le (measurable_largest I N hN h0) hg))
end GlobalTheory.FlagMeas
