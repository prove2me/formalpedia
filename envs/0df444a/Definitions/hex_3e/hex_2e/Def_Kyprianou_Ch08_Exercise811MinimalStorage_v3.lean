-- Prove2me | Definitions.hex_3e.hex_2e.Def_Kyprianou_Ch08_Exercise811MinimalStorage_v3
-- name    : Kyprianou_Ch08_Exercise811MinimalStorage_v3
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T12:06:40.76904+00:00
-- url     : https://prove2.me/theorems/3e2e4df9-3507-5aa7-9d16-13dfaa2a6869
-- title:
--   Capped storage with minimal regulators and signed input
-- statement:
--   Use arrivals minus service as the input, hence minus the spectrally negative driving process in the textbook convention. Both regulators are nondecreasing càdlàg functions whose Stieltjes measures charge only the appropriate post-jump boundary. The workload is càdlàg, remains in its band, and the corrected exercise still requires existence and uniqueness.
-- source:
--   Kyprianou (2006), Chapter 4 §4.1 and Exercise 8.11(iii); Kruk et al. (2007), Theorem 1.4.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! Two-sided storage in the arrivals-minus-service convention. -/

open MeasureTheory Set Filter ProbabilityTheory
set_option autoImplicit false
open scoped NNReal ENNReal Topology

namespace Kyprianou.Ch08.StorageV2

open scoped _root_.Classical in
/-- Stieltjes measure of a nondecreasing storage regulator on nonnegative time.
Extend to negative time by its value at zero. On the good source paths the
regulator is nondecreasing, right-continuous and initially zero, so this
measure gives mass `R t - R s` to `(s,t]` for `0 ≤ s ≤ t`. -/
noncomputable def storageRegulatorStieltjes {Ω : Type*}
    (R : ℝ≥0 → Ω → ℝ) (ω : Ω) : Measure ℝ :=
  if h : Monotone (fun t : ℝ => R t.toNNReal ω) then h.stieltjesFunction.measure else 0

/-- Càdlàg workload and regulators, with measure complementarity at the
post-jump workload. The underlying interval-contact fields are retained
but are implied by the displayed Stieltjes conditions. -/
structure MinimalCappedStorage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ)
    extends CappedStorage P input initial capacity where
  regulatorWorkloadCadlag : ∀ ω ∈ toCappedStorage.good,
    ProbabilityTheory.IsCadlag (fun t => workload t ω) ∧
    ProbabilityTheory.IsCadlag (fun t => lowerRegulator t ω) ∧
    ProbabilityTheory.IsCadlag (fun t => upperRegulator t ω)
  lowerPostContact : ∀ ω ∈ toCappedStorage.good,
    storageRegulatorStieltjes lowerRegulator ω
      {t : ℝ | 0 ≤ t ∧ 0 < workload t.toNNReal ω} = 0
  upperPostContact : ∀ ω ∈ toCappedStorage.good,
    storageRegulatorStieltjes upperRegulator ω
      {t : ℝ | 0 ≤ t ∧ workload t.toNNReal ω < capacity} = 0

def HasUniqueMinimalCappedStorage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (input : ℝ≥0 → Ω → ℝ) (initial capacity : ℝ) : Prop :=
  ∃ S : MinimalCappedStorage P input initial capacity,
    ∀ T : MinimalCappedStorage P input initial capacity,
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        S.workload t ω = T.workload t ω ∧
        S.lowerRegulator t ω = T.lowerRegulator t ω ∧
        S.upperRegulator t ω = T.upperRegulator t ω

/-- Corrected Exercise 8.11(iii): in the book's convention X is service minus
arrivals, so the unregulated workload is x−X. The storage assertion retains
existence and uniqueness of the full two-sided capped workload/regulators. -/
def exercise8_11_iii_postContactCorrected : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
    (W : ℝ → ℝ → ℝ),
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
    StageB.HasSourceScaleFamily ψ W →
    ∀ (q x c : ℝ), 0 < q → 0 < x → x < c →
      let input := fun t ω => -D.X t ω
      HasUniqueMinimalCappedStorage P input x c ∧
      Zscale q (W q) c ≠ 0 ∧
      ∀ S : MinimalCappedStorage P input x c,
        (∫ ω, discountedAt q (cappedEmptyingTime S.toCappedStorage ω) ∂P) =
          Zscale q (W q) (c - x) / Zscale q (W q) c

/-- Purely pathwise pre-emptying identity, with the weak hit kept explicit.
The reserve starts strictly interior, removing initial-clock edge cases. -/
def storage_preEmptying_clippingObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x c : ℝ), 0 < x → x < c →
    ∀ S : MinimalCappedStorage P (fun t ω => -D.X t ω) x c,
      ∀ᵐ ω ∂P,
        cappedEmptyingTime S.toCappedStorage ω =
          tauWeakAbove (reflectAtInf D.X (c-x)) c ω ∧
        ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < cappedEmptyingTime S.toCappedStorage ω →
          S.workload t ω = c - reflectAtInf D.X (c-x) t ω

/-- The two first-passage conventions are distinct and require a proof of
agreement for the infimum-reflected process. -/
def storage_reflectedWeakStrictObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x c : ℝ), 0 < x → x < c →
      ∀ᵐ ω ∂P, tauWeakAbove (reflectAtInf D.X (c-x)) c ω =
        reflectedInfExit D.X (c-x) c ω

def storage_constructionObligation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x c : ℝ), 0 < x → x < c →
    HasUniqueMinimalCappedStorage P (fun t w => -D.X t w) x c

end Kyprianou.Ch08.StorageV2

namespace Kyprianou.Ch08.StageB
def sourceCertificate_exercise8_11_v3 : Prop :=
  exercise8_11_i ∧ exercise8_11_ii ∧ StorageV2.exercise8_11_iii_postContactCorrected
end Kyprianou.Ch08.StageB


