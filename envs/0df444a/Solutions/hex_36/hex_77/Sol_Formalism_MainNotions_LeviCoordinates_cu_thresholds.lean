-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_thresholds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:38:13.48615+00:00
-- url     : https://prove2.me/submissions/31e614e6-d4f0-44b3-b541-2e2dd2d82e67

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_49.hex_d8.Thm_Formalism_MainNotions_LeviCoordinates_two_q0_le_n
import Theorems.hex_23.hex_cf.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_cusp_threshold_bound
import Theorems.hex_51.hex_a1.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_threshCuspOp
import Theorems.hex_38.hex_1d.Thm_Formalism_HermitianLatticeCounting_Final_NearFarVolumeBounds_threshCount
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
theorem _root_.solution (X : CData) {C : ℝ} (hC : 46 ≤ C) (h2 : X.GapAboveSquareRootThreshold C) (v : InfinitePlace X.I.F)
    (hq : 1 ≤ q0At X.I v) :
    2 * (X.I.n : ℝ) * Real.sqrt (2 * (q0At X.I v : ℝ)) + 2 * (X.I.n : ℝ) ^ 2 <
        X.h / 8 / Real.sqrt (2 * (q0At X.I v : ℝ)) ∧
      16 * (2 * (X.I.n : ℝ) ^ 2) * Real.sqrt (2 * (q0At X.I v : ℝ)) ≤ X.h ∧
      16 * (X.I.n : ℝ) * (q0At X.I v : ℝ) ^ ((3 : ℝ) / 2) < X.h := by
  have hpos : 0 ≤ (X.I.n : ℝ) ^ 2 * Real.sqrt (q0At X.I v : ℝ) := by positivity
  have h46 : 46 * (X.I.n : ℝ) ^ 2 * Real.sqrt (q0At X.I v : ℝ) ≤ X.h := by
    refine le_trans ?_ (h2 v)
    nlinarith
  have h40 : 40 * (X.I.n : ℝ) ^ 2 * Real.sqrt (q0At X.I v : ℝ) ≤ X.h := by
    refine le_trans ?_ h46
    nlinarith
  have h2q := two_q0_le_n X.I v
  refine ⟨Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.cusp_threshold_bound X.I.n (q0At X.I v) X.h hq h2q h40,
    Formalism.HermitianLatticeCounting.Final.NearFarVolumeBounds.threshCount X.I.n (q0At X.I v) X.h h46,
    ((Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.threshCuspOp X.I.n (q0At X.I v) X.h hq).2 (by omega) h40).2⟩
end Formalism.MainNotions.LeviCoordinates
