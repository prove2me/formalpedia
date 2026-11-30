-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.negativeIncrementBoundImpliesFiniteJumpVariation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:55:29.915527+00:00
-- url     : https://prove2.me/submissions/f1080513-7cd3-4549-bc64-57652cf861c1

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_32.hex_30.Thm_Kyprianou_Ch02_canonicalMarginalSmallTimeDataV2
import Theorems.hex_6e.hex_9e.Thm_Kyprianou_Ch02_interiorLinearCutoffSequenceV1
import Theorems.hex_15.hex_46.Thm_Kyprianou_Ch02_levyBoundedContinuousVanishingNearZeroIntegrableV1
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- A bound on the negative truncated moment controls both signs through the
common-sequence signed drift limit, and hence controls the Lévy first moment. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBound : ∃ (C : Real) (δ : NNReal), 0 ≤ C ∧ 0 < δ ∧
      ∀ t : NNReal, 0 < t → t < δ →
        (∫ w, min 1 (max 0 (-X t w)) ∂P) ≤ C * (t : Real)) :
    (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ := by
  obtain ⟨C,δ,hC,hδ,hbound⟩ := hBound
  obtain ⟨T,hbT,hσT,hνT,hchar⟩ :=
    Kyprianou.Ch06.Bridges.tripletToPublished P X b sigma2 nu hX.1 hTriplet
  let M (t : {t : Real // 0 < t}) : ProbabilityMeasure Real :=
    ⟨P.map (X t.val.toNNReal), Measure.isProbabilityMeasure_map (hX.1 _).aemeasurable⟩
  have hM (t : {t : Real // 0 < t}) (ξ : Real) :
      charFun (M t : Measure Real) ξ =
        Complex.exp ((t.val : Complex) * Kyprianou.Ch01.levyTripleExponent T ξ) := by
    simpa [M,Real.coe_toNNReal _ t.property.le] using hchar t.val.toNNReal ξ
  obtain ⟨r,d,v,ts,hr,hatom,hts,hdrift,hvar,hbd,hvv,hjump⟩ :=
    Kyprianou.Ch02.canonicalMarginalSmallTimeDataV2 M T hM
  have hr0 : 0 < r := by linarith [hr.1]
  have hδR : 0 < (δ : Real) := NNReal.coe_pos.mpr hδ
  have hsmall : ∀ᶠ k in atTop, (ts k).val < (δ : Real) :=
    hts.eventually (gt_mem_nhds hδR)
  let negPart (x : Real) := min 1 (max 0 (-x))
  let signed (x : Real) := {x : Real | |x| < r}.indicator id x
  have hneg0 (x : Real) : 0 ≤ negPart x := by dsimp [negPart]; positivity
  have hneg1 (x : Real) : negPart x ≤ 1 := min_le_left _ _
  have hnegm : Measurable negPart := (continuous_const.min
    (continuous_const.max continuous_neg)).measurable
  have hsgnm : Measurable signed := measurable_id.indicator (measurableSet_lt continuous_abs.measurable measurable_const)
  have hsgnb (x : Real) : |signed x| ≤ 1 := by
    by_cases hx : |x| < r
    · simpa [signed,hx] using hx.le.trans hr.2
    · simp [signed,hx]
  have hmoment (k : Nat) (hk : (ts k).val < (δ : Real)) :
      (ts k).val⁻¹ * (∫ x, negPart x ∂(M (ts k) : Measure Real)) ≤ C := by
    have ht0 := (ts k).property
    have hn : 0 < (ts k).val.toNNReal := Real.toNNReal_pos.mpr ht0
    have hl : (ts k).val.toNNReal < δ := NNReal.coe_lt_coe.mp
      (by simpa [Real.coe_toNNReal _ ht0.le] using hk)
    have hh := hbound _ hn hl
    change (ts k).val⁻¹ * (∫ x, negPart x ∂P.map (X (ts k).val.toNNReal)) ≤ C
    rw [integral_map (hX.1 _).aemeasurable hnegm.aestronglyMeasurable]
    change _ * (∫ w, min 1 (max 0 (-X _ w)) ∂P) ≤ _
    calc
      _ ≤ (ts k).val⁻¹ * (C * (↑((ts k).val.toNNReal) : Real)) :=
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr ht0.le)
      _ = C := by rw [Real.coe_toNNReal _ ht0.le]; field_simp
  obtain ⟨f,hf0,hfle,hzero,hlim⟩ := Kyprianou.Ch02.interiorLinearCutoffSequenceV1 r hr0
  let negMap : C(Real, Real) := ⟨fun x => -x, continuous_neg⟩
  let g (n : Nat) : BoundedContinuousFunction Real Real := f n + (f n).compContinuous negMap
  have hg (n : Nat) (x : Real) : g n x = f n x + f n (-x) := rfl
  have hg0 (n : Nat) (x : Real) : 0 ≤ g n x := by rw [hg]; exact add_nonneg (hf0 n x) (hf0 n (-x))
  have hgzero (n : Nat) : ∃ a > 0, ∀ x, |x| < a → g n x = 0 := by
    obtain ⟨a,ha,hz⟩ := hzero n
    refine ⟨a,ha,fun x hx => ?_⟩
    rw [hg,hz x hx,hz (-x) (by simpa using hx),add_zero]
  have hgle (n : Nat) (x : Real) : g n x ≤ signed x + 2 * negPart x := by
    rw [hg]
    have h1 := hfle n x
    have h2 := hfle n (-x)
    by_cases hx : |x| < r
    · by_cases hxp : 0 < x
      · have hxr : x < r := (abs_of_pos hxp ▸ hx)
        have hn : -x ∉ Ioo (0 : Real) r := by intro h; have hh := h.1; linarith
        rw [indicator_of_mem (show x ∈ Ioo (0 : Real) r from ⟨hxp,hxr⟩)] at h1
        rw [indicator_of_notMem hn] at h2
        change f n x ≤ x at h1
        have hn0 := hneg0 x
        simp [signed,hx]; linarith
      · have hx0 : x ≤ 0 := le_of_not_gt hxp
        have h1' : x ∉ Ioo (0 : Real) r := fun h => hxp h.1
        have h2le : (Ioo (0 : Real) r).indicator id (-x) ≤ -x := by
          by_cases hm : -x ∈ Ioo (0 : Real) r <;> simp [hm,hx0]
        rw [indicator_of_notMem h1'] at h1
        have hx1 : -x ≤ 1 := by rw [abs_of_nonpos hx0] at hx; exact hx.le.trans hr.2
        simp [signed,hx,negPart,max_eq_right (neg_nonneg.mpr hx0),min_eq_right hx1]
        linarith
    · have h1' : x ∉ Ioo (0 : Real) r := fun h => hx (by rw [abs_of_pos h.1]; exact h.2)
      have h2' : -x ∉ Ioo (0 : Real) r := fun h => hx (by
        have hh : |-x| < r := by rw [abs_of_pos h.1]; exact h.2
        simpa using hh)
      rw [indicator_of_notMem h1'] at h1
      rw [indicator_of_notMem h2'] at h2
      have hh := hneg0 x
      simp [signed,hx]; linarith
  have hsgnInt (k : Nat) : Integrable signed (M (ts k) : Measure Real) :=
    (integrable_const (1 : Real)).mono' hsgnm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hsgnb x)
  have hnegInt (k : Nat) : Integrable negPart (M (ts k) : Measure Real) :=
    (integrable_const (1 : Real)).mono' hnegm.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hneg0 x)]; exact hneg1 x)
  have hlimsigned : Tendsto (fun k => (ts k).val⁻¹ *
      ∫ x, signed x ∂(M (ts k) : Measure Real)) atTop (𝓝 d) := by
    simpa [signed,integral_indicator (measurableSet_lt continuous_abs.measurable measurable_const)] using hdrift
  have htest (n : Nat) : ∫ x, g n x ∂T.levyMeasure ≤ d + 1 + 2*C := by
    apply le_of_tendsto (hjump (g n) (hgzero n))
    filter_upwards [hsmall,hlimsigned.eventually_le_const (show d < d+1 by linarith)] with k hk hs
    have hi := integral_mono ((g n).integrable _) ((hsgnInt k).add ((hnegInt k).const_mul 2))
      (hgle n)
    change (∫ x, g n x ∂(M (ts k) : Measure Real)) ≤ (∫ x, signed x + 2 * negPart x ∂(M (ts k) : Measure Real)) at hi
    rw [integral_add (hsgnInt k) ((hnegInt k).const_mul 2),integral_const_mul] at hi
    have hmul := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr (ts k).property.le)
    have hm := hmoment k hk
    linarith
  let q (x : Real) := {x : Real | |x| < r}.indicator abs x
  have hgLim (x : Real) : Tendsto (fun n => g n x) atTop (𝓝 (q x)) := by
    have h := (hlim x).add (hlim (-x))
    have heq : (Ioo (0 : Real) r).indicator id x +
        (Ioo (0 : Real) r).indicator id (-x) = q x := by
      by_cases hp : 0 < x
      · by_cases hx : x < r
        · simp [q,abs_of_pos hp,hx,hp,show ¬ 0 < -x by linarith,Set.indicator_apply]
        · simp [q,abs_of_pos hp,hx,hp,show ¬ 0 < -x by linarith,Set.indicator_apply]
      · by_cases hn : x < 0
        · have hm : 0 < -x := by linarith
          by_cases hx : -x < r <;> simp [q,abs_of_neg hn,hx,hp,hm,Set.indicator_apply]
        · have hx : x = 0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
          simp [q,hx,Set.indicator_apply]
    rw [← heq]
    exact h.congr' (Eventually.of_forall fun n => (hg n x).symm)
  have hnuInt (n : Nat) : Integrable (g n) T.levyMeasure := by
    obtain ⟨a,ha,hz⟩ := hgzero n
    exact Kyprianou.Ch02.levyBoundedContinuousVanishingNearZeroIntegrableV1
      T.levyMeasure T.levyMeasure_isLevyMeasure (g n) a ha hz
  have hbnd (n : Nat) : (∫⁻ x, ENNReal.ofReal (g n x) ∂T.levyMeasure) ≤
      ENNReal.ofReal (d+1+2*C) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hnuInt n) (Eventually.of_forall (hg0 n))]
    exact ENNReal.ofReal_le_ofReal (htest n)
  have hliminf (x : Real) : liminf (fun n => ENNReal.ofReal (g n x)) atTop =
      ENNReal.ofReal (q x) :=
    ((ENNReal.continuous_ofReal.tendsto (q x)).comp (hgLim x)).liminf_eq
  have hfat := lintegral_liminf_le (μ := T.levyMeasure) (u := atTop)
    (f := fun n x => ENNReal.ofReal (g n x))
    (fun n => ENNReal.measurable_ofReal.comp (g n).continuous.measurable)
  simp_rw [hliminf] at hfat
  have hfin : (∫⁻ x, ENNReal.ofReal (q x) ∂T.levyMeasure) < ⊤ := by
    have hlimle : liminf (fun i => ∫⁻ a, ENNReal.ofReal (g i a) ∂T.levyMeasure) atTop ≤ ENNReal.ofReal (d+1+2*C) := by
      refine liminf_le_of_le (h := ?_)
      intro c hc
      obtain ⟨n,hn⟩ := hc.exists
      exact hn.trans (hbnd n)
    exact (hfat.trans hlimle).trans_lt ENNReal.ofReal_lt_top
  have htail := levy_foundations_finiteTail T.levyMeasure T.levyMeasure_isLevyMeasure hr0
  let S : Set Real := {x | r ≤ |x|}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hI : MeasurableSet (Ioo (-1 : Real) 1) := measurableSet_Ioo
  have hle : (∫⁻ x, (Ioo (-1 : Real) 1).indicator (fun x => ENNReal.ofReal |x|) x
      ∂T.levyMeasure) ≤
      ∫⁻ x, ENNReal.ofReal (q x) + S.indicator (fun _ => (1 : ENNReal)) x ∂T.levyMeasure := by
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ Ioo (-1 : Real) 1
    · rw [indicator_of_mem hx]
      by_cases hxr : |x| < r
      · simp [q,hxr,le_add_right]
      · have hxs : x ∈ S := le_of_not_gt hxr
        change ENNReal.ofReal |x| ≤ ENNReal.ofReal (q x) + S.indicator (fun _ => (1 : ENNReal)) x
        rw [indicator_of_mem hxs]
        have hh : ENNReal.ofReal |x| ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (abs_lt.mpr hx).le
        exact hh.trans (by simp)
    · simp [indicator_of_notMem hx]
  have hqm : Measurable (fun x => ENNReal.ofReal (q x)) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.indicator
      (measurableSet_lt continuous_abs.measurable measurable_const))
  rw [lintegral_indicator hI,lintegral_add_left hqm,
    lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply_univ] at hle
  rw [← hνT]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin,htail⟩)
