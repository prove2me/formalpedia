-- Prove2me | Definitions.hex_87.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralUnitMatrixGauge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:36:27.863797+00:00
-- url     : https://prove2.me/theorems/87ad4e1c-f370-4a23-be8f-4e2ed10f8607
-- title:
--   Exists Integral Unit Matrix Gauge
-- statement:
--   Definitions and structural lemmas for Exists Integral Unit Matrix Gauge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralUnitMatrixGauge.lean

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_f2.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_CalcExp
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalSecondPointDerivativeSecondCoordinate
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowerSeriesExpIntegralCanonGaugeAdditiveSecond
import Theorems.hex_48.hex_88.Thm_GlobalTheory_FramePull_ExpIntegral_add
import Theorems.hex_7a.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_zero
import Theorems.hex_d4.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_expS_add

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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing GlobalTheory.QuadDeriv
namespace GlobalTheory.MatrixGauge
section Small
variable (R : Type) [CommRing R] {d : ℕ} {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {m : ℕ}
def Small (f : PS k m d) : Prop :=
  constantCoeff f = 0 ∧ ∃ w : PS R m d, constantCoeff w = 1 ∧ FB.toK k w = FB.expS k f
def IsBase (P : Pt k m d) : Prop := ∃ Q : Pt R m d, GP Q ∧ P = mapP (algebraMap R k) Q
variable {R}
theorem small_zero : Small R (0 : PS k m d) :=
  ⟨map_zero _, 1, map_one _, by
    rw [FB.toK, map_one, FB.expS, ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.exp_zero]⟩
theorem Small.add {f g : PS k m d} (hf : Small R f) (hg : Small R g) : Small R (f + g) := by
  obtain ⟨f0, v, v1, hv⟩ := hf
  obtain ⟨g0, w, w1, hw⟩ := hg
  refine ⟨by simp [f0, g0], v * w, by simp [v1, w1], ?_⟩
  rw [FB.toK, map_mul, gt_expS_add _ _ f0 g0]
  exact congrArg₂ (· * ·) hv hw
theorem Small.sum {ι : Type} (s : Finset ι) {f : ι → PS k m d} (hf : ∀ i, Small R (f i)) :
    Small R (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Small R) (fun _ _ => Small.add) small_zero fun i _ => hf i
end Small
section Points
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra R k] (B : FB R d O) {m : ℕ}
end Points
section Gauge
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k] {B : FB R d O} {h : PS k 2 d} {m : ℕ}
end Gauge
end GlobalTheory.MatrixGauge
namespace GlobalTheory
open MatrixGauge
end GlobalTheory


