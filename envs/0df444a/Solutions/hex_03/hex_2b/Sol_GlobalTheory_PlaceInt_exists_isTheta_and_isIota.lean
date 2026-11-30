-- Prove2me | solution 1 for GlobalTheory.PlaceInt.exists_isTheta_and_isIota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:06:32.465894+00:00
-- url     : https://prove2.me/submissions/f5dde916-3cff-437e-917e-8847b8f70833

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_28.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GaugeThirdDifferenceSymmetryIntegralExponentials
import Theorems.hex_3e.hex_37.Thm_GlobalTheory_PlaceInt_ThetaInt_exists_theta
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_PlaceInt_ThetaInt_exists_iota

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt
namespace GlobalTheory.PlaceInt
theorem _root_.solution :
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
      (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB V d O) (K : Type) [Field K] [Algebra ℚ K] [Algebra V K]
      [IsFractionRing V K] (h : PS K 2 d) (w0 : O), B.IsCanonGauge K h →
      (∃ Θ : PS V 3 d, IsTheta B K h w0 Θ) ∧ ∃ jo : PS V 1 d, IsIota B K h w0 jo := by
  intro V _ _ _ _ _ d O _ _ B K _ _ _ _ h w0 hh
  exact ⟨ThetaInt.exists_theta K B (IsFractionRing.injective V K) hh w0, ThetaInt.exists_iota K B (IsFractionRing.injective V K) hh w0⟩
end GlobalTheory.PlaceInt
