-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cuspidal_range_of_fine_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:56:49.797188+00:00
-- url     : https://prove2.me/submissions/1fedb6ca-0edc-478b-b73b-a158d11c38b2

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_8c.hex_5a.Thm_Formalism_MainNotions_LeviCoordinates_cu_leftInv
import Theorems.hex_68.hex_7a.Thm_Formalism_MainNotions_LeviCoordinates_cuspidal_range_of_repro_unipotent
import Theorems.hex_5e.hex_b8.Thm_Formalism_MainNotions_LeviCoordinates_cu_reproStep_of
import Theorems.hex_36.hex_77.Thm_Formalism_MainNotions_LeviCoordinates_cu_thresholds
import Theorems.hex_2d.hex_fb.Thm_Formalism_MainNotions_LeviCoordinates_cu_growthStep_of
import Theorems.hex_8c.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_cu_nullStep_of
import Theorems.hex_fe.hex_6c.Thm_Formalism_MainNotions_LeviCoordinates_cu_measStep_of
import Theorems.hex_30.hex_0a.Thm_Formalism_MainNotions_LeviCoordinates_cu_pointRepro_of
import Theorems.hex_a2.hex_a4.Thm_Formalism_MainNotions_LeviCoordinates_cu_unipStep_of
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A C : ℝ} (hn₀ : 1 ≤ n₀)
    (hC : 46 ≤ C) (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower) (h2 : X.GapAboveSquareRootThreshold C) (hE : X.LowProj) (hF : cu.FinStep X)
    (hS : cu.Fine X) : X.CuspStep := by
  obtain ⟨sU, sH, sS, sK, sR, sI, sE, sM, sC⟩ := hS
  have hf : X.μf.IsHaarMeasure := hX.2.1.2.2.2.1
  have hfd : X.I.IsFundDom (cu_mu X) X.fund := hX.2.1.2.2.2.2.1
  have hL := cu_leftInv X hf
  have hn : 1 ≤ X.I.n := le_trans hn₀ hX.1.1
  refine cuspidal_range_of_repro_unipotent X hf
    (cu_reproStep_of X (fun v hq => (cu_thresholds X hC h2 v hq).1) sH
      (cu_growthStep_of X D hdec hX h1 hE (fun v hq => (cu_thresholds X hC h2 v hq).2.1) hn sS
        (cu_nullStep_of X sM hL sC hfd) sK hF)
      (cu_measStep_of X sM hL sE) (cu_pointRepro_of X sM hL sR)) (cu_unipStep_of X sM hL sU sI)
end Formalism.MainNotions.LeviCoordinates
