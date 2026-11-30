-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.bvNonzeroDriftEntranceClassification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:00:18.026834+00:00
-- url     : https://prove2.me/submissions/3152e0fb-4786-4de5-95d2-a0eeab1f78d2

import Theorems.hex_6d.hex_eb.Thm_Kyprianou_Ch04_bvPathRepV1
import Theorems.hex_8a.hex_72.Thm_Kyprianou_Ch04_bvCompactPathDerivativeV1
import Theorems.hex_b2.hex_71.Thm_Kyprianou_Ch04_rationalSlopeAtInteriorV1
import Theorems.hex_c8.hex_0d.Thm_Kyprianou_Ch04_stationaryRationalDriftAtOriginV1
import Theorems.hex_43.hex_aa.Thm_Kyprianou_Ch04_rationalRightLimitBridgeV1
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory ProbabilityTheory Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology

/-- Complete the general bounded-variation small-time drift limit. -/
theorem bv_slope_general
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal -> Omega -> Real)
    (hLevy : ProbabilityTheory.IsLevyProcess X P)
    (triplet : ProbabilityTheory.LevyKhintchineTriple)
    (hTriplet : forall (t : NNReal) (xi : Real),
      charFun (P.map (X t)) xi =
        Complex.exp (((t : Real) : Complex) *
          Kyprianou.Ch01.levyTripleExponent triplet xi))
    (hBV : triplet.gaussianVariance = 0 ∧
      (∫⁻ y in Set.Ioo (-1 : Real) 1,
        ENNReal.ofReal |y| ∂triplet.levyMeasure) < ⊤)
    (drift : Real)
    (hDrift : drift =
       triplet.drift -
         ∫ y in Set.Ioo (-1 : Real) 1, y ∂triplet.levyMeasure)
    :
    ∀ᵐ omega : Omega ∂P,
      Tendsto (fun t : NNReal => X t omega / (t : Real))
        (nhdsWithin (0 : NNReal) (Set.Ioi 0))
        (nhds drift) := by
  have hrep := Kyprianou.Ch04.bvPathRepV1 P X hLevy triplet hTriplet hBV drift hDrift
  have hA : ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun r : ℚ =>
        (X (Real.toNNReal s + Real.toNNReal (r : ℝ)) ω - X (Real.toNNReal s) ω) /
          (Real.toNNReal (r : ℝ) : ℝ))
        (nhdsWithin (0 : ℚ) (Ioi 0)) (nhds drift) := by
    filter_upwards [hrep] with ω hr
    filter_upwards [Kyprianou.Ch04.bvCompactPathDerivativeV1 (fun t => X t ω) drift hr,
      ae_restrict_mem measurableSet_Ioo] with s hs hm
    exact Kyprianou.Ch04.rationalSlopeAtInteriorV1 (fun t => X t ω) drift s hm.1.le hs
  have h0 := Kyprianou.Ch04.stationaryRationalDriftAtOriginV1 P X hLevy drift hA
  filter_upwards [h0, hLevy.cadlag_ae] with ω hω hc
  apply (Kyprianou.Ch04.rationalRightLimitBridgeV1 (fun t => X t ω / (t : ℝ)) drift ?_).mp hω
  intro t ht
  exact (hc t).1.div continuous_subtype_val.continuousWithinAt (by exact_mod_cast ht.ne')

/-- Arbitrarily early entrance forces the infimum of entrance times to be zero. -/
theorem early_hits_zero {Omega : Type} (X : NNReal → Omega → Real)
    (w : Omega) (B : Set Real)
    (h : ∀ r : NNReal, 0 < r → ∃ t : NNReal, 0 < t ∧ t < r ∧ X t w ∈ B) :
    firstEntranceTime X 0 B w = 0 := by
  apply le_antisymm
  · by_contra! hb
    obtain ⟨v, hv, hvq⟩ := exists_between hb
    have hvt : v ≠ ⊤ := ne_of_lt (hvq.trans_le le_top)
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp hvt
    have hr : 0 < r := WithTop.coe_lt_coe.mp hv
    obtain ⟨t, ht, htr, hB⟩ := h r hr
    have hle : firstEntranceTime X 0 B w ≤ (t : WithTop NNReal) :=
      sInf_le ⟨t, ⟨ht, by simpa only [zero_add] using hB⟩, rfl⟩
    exact (not_le_of_gt (WithTop.coe_lt_coe.mpr htr |>.trans hvq)) hle
  · exact bot_le


/-- A positive or negative small-time ratio gives the corresponding strict sign on a right interval. -/
theorem sign_interval_of_slope (x : NNReal → ℝ) (d : ℝ)
    (hs : Tendsto (fun t : NNReal => x t / (t : ℝ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d)) (hd : d ≠ 0) :
    ∃ r : NNReal, 0 < r ∧ ∀ t : NNReal, 0 < t → t < r →
      ((0 < d → 0 < x t) ∧ (d < 0 → x t < 0)) := by
  have he : ∀ᶠ t in nhdsWithin (0 : NNReal) (Set.Ioi 0),
      (0 < d → 0 < x t / (t : ℝ)) ∧ (d < 0 → x t / (t : ℝ) < 0) := by
    rcases lt_or_gt_of_ne hd with h | h
    · filter_upwards [(tendsto_order.mp hs).2 0 h] with t ht
      exact ⟨fun h' => False.elim ((not_lt_of_gt h) h'), fun _ => ht⟩
    · filter_upwards [(tendsto_order.mp hs).1 0 h] with t ht
      exact ⟨fun _ => ht, fun h' => False.elim ((not_lt_of_gt h) h')⟩
  obtain ⟨e, he0, hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨e.toNNReal, Real.toNNReal_pos.mpr he0, ?_⟩
  intro t ht htr
  have htball : t ∈ Metric.ball (0 : NNReal) e ∩ Set.Ioi 0 := by
    refine ⟨?_, ht⟩
    rw [Metric.mem_ball, NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg t.coe_nonneg]
    have h := NNReal.coe_lt_coe.mpr htr
    simpa [Real.toNNReal_of_nonneg he0.le] using h
  have hh := hball htball
  have htp := NNReal.coe_pos.mpr ht
  exact ⟨fun h => (div_pos_iff.mp (hh.1 h)).elim And.left
      (fun hn => False.elim ((not_lt_of_gt htp) hn.2)),
    fun h => (div_neg_iff.mp (hh.2 h)).elim
      (fun hn => False.elim ((not_lt_of_gt htp) hn.2)) And.left⟩

/-- The signed BV drift determines both regularities. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hNZ : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) ≠ 0) :
    (IsRegularFor P X 0 (Set.Ici 0) ↔ 0 < (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu)) ∧
    (IsRegularFor P X 0 (Set.Ioi 0) ↔ 0 < (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu)) := by
  let d := b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu
  obtain ⟨T, hb, hs, hn, hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  have hnorm := Kyprianou.Ch06.Bridges.genericZeroNormalisation P X hX.2.1
  have hcharN (t : NNReal) (xi : ℝ) :
      charFun (P.map (fun w => if t = 0 then 0 else X t w)) xi =
        Complex.exp (((t : ℝ) : ℂ) * Kyprianou.Ch01.levyTripleExponent T xi) := by
    have heq : (fun w => if t = 0 then 0 else X t w) =ᵐ[P] X t := by
      filter_upwards [hnorm] with w hw using hw t
    rw [Measure.map_congr heq, hchar]
  have hsl := bv_slope_general P (fun t w => if t = 0 then 0 else X t w)
    (Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX)
    T hcharN (by simpa [hs, hn] using hBV) d (by simp [d, hb, hn])
  have hsign : ∀ᵐ w ∂P, ∃ r : NNReal, 0 < r ∧ ∀ t : NNReal, 0 < t → t < r →
      ((0 < d → 0 < X t w) ∧ (d < 0 → X t w < 0)) := by
    filter_upwards [hsl, hnorm] with w hw hnw
    have heq : (fun t : NNReal => (if t = 0 then 0 else X t w) / (t : ℝ)) =
        (fun t : NNReal => X t w / (t : ℝ)) := by
      funext t
      rw [hnw t]
    rw [heq] at hw
    exact sign_interval_of_slope (fun t => X t w) d hw hNZ
  have hpos (B : Set ℝ) (hB : Set.Ioi 0 ⊆ B) (hd : 0 < d) :
      IsRegularFor P X 0 B := by
    have hAE : ∀ᵐ w ∂P, firstEntranceTime X 0 B w = 0 := by
      filter_upwards [hsign] with w hw
      obtain ⟨r, hr, hs⟩ := hw
      apply early_hits_zero
      intro v hv
      obtain ⟨t, ht, htv⟩ := exists_between (lt_min hr hv)
      exact ⟨t, ht, (lt_min_iff.mp htv).2, hB ((hs t ht (lt_min_iff.mp htv).1).1 hd)⟩
    unfold IsRegularFor
    have heq : {w | firstEntranceTime X 0 B w = 0} =ᵐ[P] Set.univ := by
      filter_upwards [hAE] with w hw
      apply propext
      change (firstEntranceTime X 0 B w = 0) ↔ True
      simp only [hw]
    rw [measure_congr heq, measure_univ]
  have hneg (B : Set ℝ) (hB : B ⊆ Set.Ici 0) (hd : d < 0) :
      ¬ IsRegularFor P X 0 B := by
    have hAE : ∀ᵐ w ∂P, firstEntranceTime X 0 B w ≠ 0 := by
      filter_upwards [hsign] with w hw
      obtain ⟨r, hr, hs⟩ := hw
      have hle : (r : WithTop NNReal) ≤ firstEntranceTime X 0 B w := by
        apply le_sInf
        rintro _ ⟨t, ⟨ht, hhit⟩, rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra! htr
        have hnonneg := hB hhit
        change 0 ≤ (0 : ℝ) + X t w at hnonneg
        exact (not_le_of_gt ((hs t ht htr).2 hd)) (by simpa only [zero_add] using hnonneg)
      intro h
      rw [h] at hle
      exact (not_le_of_gt hr) (WithTop.coe_le_coe.mp hle)
    intro h
    unfold IsRegularFor at h
    have heq : {w | firstEntranceTime X 0 B w = 0} =ᵐ[P] (∅ : Set Omega) := by
      filter_upwards [hAE] with w hw
      apply propext
      change (firstEntranceTime X 0 B w = 0) ↔ False
      simp only [hw]
    rw [measure_congr heq, measure_empty] at h
    exact zero_ne_one h
  change (IsRegularFor P X 0 (Set.Ici 0) ↔ 0 < d) ∧
    (IsRegularFor P X 0 (Set.Ioi 0) ↔ 0 < d)
  rcases lt_or_gt_of_ne (show d ≠ 0 from hNZ) with hd | hd
  · have hc := hneg (Set.Ici 0) (Subset.rfl) hd
    have ho := hneg (Set.Ioi 0) Set.Ioi_subset_Ici_self hd
    exact ⟨iff_of_false hc (not_lt_of_gt hd), iff_of_false ho (not_lt_of_gt hd)⟩
  · have hc := hpos (Set.Ici 0) Set.Ioi_subset_Ici_self hd
    have ho := hpos (Set.Ioi 0) (Subset.rfl) hd
    exact ⟨iff_of_true hc hd, iff_of_true ho hd⟩
