-- Prove2me | solution 1 for realLevyIntegerPrefixMomentBoundWithMeasurablePathProxyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:06:18.075484+00:00
-- url     : https://prove2.me/submissions/d20925e6-cda6-4dcc-93b3-93fcf853a6af

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false
private noncomputable def pathUpperMaximumSamplesV1 (t : NNReal) : ℕ → NNReal
  | 0 => 0
  | 1 => t
  | j+2 => TopologicalSpace.denseSeq NNReal j
private noncomputable def measurablePathUpperMaximumV1 (t : NNReal) (f : NNReal → ℝ) : ℝ :=
  (⨆ i : ℕ, if pathUpperMaximumSamplesV1 t i ≤ t
    then ENNReal.ofReal (f (pathUpperMaximumSamplesV1 t i)) else 0).toReal
private theorem measurable_measurablePathUpperMaximumV1 (t : NNReal) :
    Measurable (measurablePathUpperMaximumV1 t) := by
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro i
  by_cases hi : pathUpperMaximumSamplesV1 t i ≤ t
  · simpa only [hi,if_true] using
      (measurable_pi_apply (pathUpperMaximumSamplesV1 t i)).ennreal_ofReal
  · simp only [hi,if_false]
    exact measurable_const
private theorem measurablePathUpperMaximumEqualsGenuineV1
    (f : NNReal → ℝ) (h0 : f 0 = 0)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t)
    (t : NNReal) (hb : BddAbove (range (fun s : Icc (0:NNReal) t => f s.1))) :
    measurablePathUpperMaximumV1 t f = sSup (f '' Icc (0:NNReal) t) := by
  let S := pathUpperMaximumSamplesV1 t
  have hd : Dense (range S) := by
    apply (TopologicalSpace.denseRange_denseSeq NNReal).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i+2,rfl⟩
  have h0' : (0:NNReal) ∈ range S := ⟨0,rfl⟩
  have ht' : t ∈ range S := ⟨1,rfl⟩
  have he : f '' Icc (0:NNReal) t = range (fun u : Icc (0:NNReal) t => f u.1) := by ext; simp
  rw [he,← iSup]
  exact AvramDividend.Classical.avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
    f hr h0 S hd h0' t ht' hb
private theorem cadlagPathIncrementBlockBoundByMeasurableMaximumV1
    (f : NNReal → ℝ)
    (hr : ∀ u, ContinuousWithinAt f (Ici u) u)
    (hl : ∀ u, u = 0 ∨ ∃ v, Tendsto f (nhdsWithin u (Iio u)) (𝓝 v))
    (i u : NNReal) (hu : u ≤ 1) :
    f (i+u)-f i ≤ measurablePathUpperMaximumV1 1 (fun r => f (i+r)-f i) := by
  let g (r : NNReal) := f (i+r)-f i
  have hg0 : g 0 = 0 := by simp [g]
  have hgr (r : NNReal) : ContinuousWithinAt g (Ici r) r := by
    apply ContinuousWithinAt.sub _ continuousWithinAt_const
    exact (hr (i+r)).comp (continuousAt_const.add continuousAt_id).continuousWithinAt
      (fun _ h => add_le_add_right h i)
  obtain ⟨C,hC⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc f hr (fun t => by
    rcases hl t with h|h
    · subst t; exact ⟨f 0,by simp⟩
    · exact h) (i+1)
  have hb : BddAbove (range (fun t : Icc (0:NNReal) 1 => g t.1)) := by
    refine ⟨C-f i,?_⟩
    rintro _ ⟨a,rfl⟩
    apply sub_le_sub_right
    exact hC ⟨⟨i+a.1,⟨zero_le,add_le_add_right a.2.2 i⟩⟩,rfl⟩
  rw [measurablePathUpperMaximumEqualsGenuineV1 g hg0 hgr 1 hb]
  obtain ⟨D,hD⟩ := hb
  apply le_csSup
  · refine ⟨D,?_⟩
    rintro x ⟨t,ht,rfl⟩
    exact hD ⟨⟨t,ht⟩,rfl⟩
  · exact ⟨u,⟨zero_le,hu⟩,rfl⟩
private theorem pathPrefixMaximumBoundedByPositiveUnitBlockSumV1
    (X : NNReal → ℝ) (h0 : X 0 = 0) (B : ℕ → ℝ) (hB0 : ∀ j, 0 ≤ B j)
    (hB : ∀ (j : ℕ) (t : NNReal), t ≤ 1 → X ((j:NNReal)+t)-X (j:NNReal) ≤ B j) :
    ∀ (n : ℕ) (t : NNReal), t ≤ (n:NNReal) → X t ≤ ∑ j ∈ Finset.range n, B j := by
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [Nat.cast_zero] at ht
    simp [le_antisymm ht zero_le,h0]
  | succ n hi =>
    intro t ht
    rw [Finset.sum_range_succ]
    by_cases h : t ≤ (n:NNReal)
    · exact (hi t h).trans (le_add_of_nonneg_right (hB0 n))
    · have hle : (n:NNReal) ≤ t := (lt_of_not_ge h).le
      have ht' : t - (n:NNReal) ≤ 1 := by
        exact tsub_le_iff_right.mpr (by simpa [Nat.cast_succ,add_comm] using ht)
      have htail := hB n (t-(n:NNReal)) ht'
      rw [add_tsub_cancel_of_le hle] at htail
      linarith [hi (n:NNReal) le_rfl]
private theorem finiteNonnegativeSumPowerBoundByCountTimesSumOfPowersV1
    {ι : Type} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (k : ℕ) (hk : 0 < k) :
    (∑ i ∈ s, f i)^k ≤ (s.card:ℝ)^k * ∑ i ∈ s, (f i)^k := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨j,hj,hjmax⟩ := s.exists_max_image f hs
    have hsum (i : ι) (hi : i ∈ s) : f i ≤ f j := hjmax i hi
    have hleft : ∑ i ∈ s, f i ≤ (s.card:ℝ) * f j := by
      simpa using (Finset.sum_le_sum (fun i hi => hsum i hi) :
        ∑ i ∈ s, f i ≤ ∑ _i ∈ s, f j)
    have hright : (f j)^k ≤ ∑ i ∈ s, (f i)^k := Finset.single_le_sum
      (fun i hi => pow_nonneg (hf i hi) _) hj
    calc
      _ ≤ ((s.card:ℝ)*f j)^k :=
        pow_le_pow_left₀ (Finset.sum_nonneg hf) hleft _
      _ = (s.card:ℝ)^k*(f j)^k := mul_pow _ _ _
      _ ≤ _ := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [hk.ne']
private theorem realLevyDeterministicPrefixMomentBoundV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (n : ℕ) (hn : 0 < n) (N : ℕ) :
    (∫⁻ w, ENNReal.ofReal ((measurablePathUpperMaximumV1 N (fun t => X t w))^n) ∂P) ≤
      ENNReal.ofReal ((N:ℝ)^(n+1)) *
      (∫⁻ w, ENNReal.ofReal ((runningMaximum X 1 w)^n) ∂P) := by
  let path (w : Omega) (t : NNReal) := X t w
  let shift (i : ℕ) (w : Omega) (t : NNReal) := X ((i:NNReal)+t) w - X i w
  let M (N : ℕ) (w : Omega) := measurablePathUpperMaximumV1 N (path w)
  let B (i : ℕ) (w : Omega) := measurablePathUpperMaximumV1 1 (shift i w)
  have hp : Measurable path := measurable_pi_lambda _ hX.1
  have hs (i : ℕ) : Measurable (shift i) := measurable_pi_lambda _ fun t =>
    (hX.1 ((i:NNReal)+t)).sub (hX.1 i)
  have hB0 (i : ℕ) (w : Omega) : 0 ≤ B i w := ENNReal.toReal_nonneg
  have hInts (i : ℕ) :
      (∫⁻ w, ENNReal.ofReal ((B i w)^n) ∂P) =
      ∫⁻ w, ENNReal.ofReal ((M 1 w)^n) ∂P := by
    let F (g : NNReal → ℝ) := ENNReal.ofReal ((measurablePathUpperMaximumV1 1 g)^n)
    have hF : Measurable F :=
      ((measurable_measurablePathUpperMaximumV1 1).pow_const n).ennreal_ofReal
    have he : P.map (shift i) = P.map path := by
      simpa [path,shift] using Bridges.chapterSixRawNaturalRestrictedShiftLawV2 P X hX
        (i:NNReal) univ MeasurableSet.univ
    have heq : (∫⁻ w, F (shift i w) ∂P) = ∫⁻ w, F (path w) ∂P := by
      rw [← lintegral_map hF (hs i),he,lintegral_map hF hp]
    simpa only [F,B,M,Nat.cast_one] using heq
  have hMaxEq (N : ℕ) : M N =ᵐ[P] runningMaximum X N := by
    filter_upwards [hX.2.1,hX.2.2.2.2] with w hzero hcad
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (path w)
      (fun u => (hcad u).1) (fun u => by
        rcases (hcad u).2 with h|h
        · subst u; exact ⟨X 0 w,by simp⟩
        · exact h) (N:NNReal)
    exact measurablePathUpperMaximumEqualsGenuineV1 (path w) hzero
      (fun u => (hcad u).1) N hb
  let G (w : Omega) (i : ℕ) := ENNReal.ofReal ((B i w)^n)
  have hG (i : ℕ) : Measurable (fun w => G w i) :=
    (((measurable_measurablePathUpperMaximumV1 1).comp (hs i)).pow_const n).ennreal_ofReal
  have hDom : ∀ᵐ w ∂P, ENNReal.ofReal ((M N w)^n) ≤
      ENNReal.ofReal ((N:ℝ)^n) * ∑ i ∈ Finset.range N, G w i := by
    filter_upwards [hMaxEq N,hX.2.1,hX.2.2.2.2] with w hM h0 hcad
    have hBlock (i : ℕ) (u : NNReal) (hu : u ≤ 1) :
        X ((i:NNReal)+u) w - X i w ≤ B i w :=
      cadlagPathIncrementBlockBoundByMeasurableMaximumV1 (path w)
        (fun t => (hcad t).1) (fun t => (hcad t).2) i u hu
    have hBnd : M N w ≤ ∑ i ∈ Finset.range N, B i w := by
      rw [hM]
      unfold runningMaximum
      have hh : ((path w) '' Icc (0:NNReal) (N:NNReal)).Nonempty := by
        exact ⟨X 0 w,mem_image_of_mem _ ⟨le_rfl,zero_le⟩⟩
      apply csSup_le hh
      rintro _ ⟨t,ht,rfl⟩
      exact pathPrefixMaximumBoundedByPositiveUnitBlockSumV1 (path w) h0
        (fun j => B j w) (fun j => hB0 j w) hBlock N t ht.2
    have hpow := (pow_le_pow_left₀ (ENNReal.toReal_nonneg : 0 ≤ M N w) hBnd n).trans
      (finiteNonnegativeSumPowerBoundByCountTimesSumOfPowersV1
        (Finset.range N) (fun i => B i w) (fun i _ => hB0 i w) n hn)
    simp only [Finset.card_range] at hpow
    have h := ENNReal.ofReal_le_ofReal hpow
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg (hB0 i w) _)] at h
    exact h
  change (∫⁻ w, ENNReal.ofReal ((M N w)^n) ∂P) ≤ _
  apply (lintegral_mono_ae hDom).trans
  have hSumMeas : Measurable (fun w => ∑ i ∈ Finset.range N, G w i) :=
    Finset.measurable_sum _ (fun i _ => hG i)
  rw [lintegral_const_mul _ hSumMeas,lintegral_finsetSum _ (fun i _ => hG i)]
  simp_rw [show ∀ i, (∫⁻ w, G w i ∂P) = ∫⁻ w, ENNReal.ofReal ((M 1 w)^n) ∂P from hInts]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← pow_succ]
  rw [lintegral_congr_ae ((hMaxEq 1).mono fun w hw => by rw [hw])]
  simp only [Nat.cast_one]
  exact le_rfl
theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) (n : ℕ) (hn : 0 < n) :
    ∃ M : ℕ → (NNReal → ℝ) → ℝ,
      (∀ N, Measurable (M N)) ∧
      (∀ᵐ w ∂P, ∀ N : ℕ, M N (fun t => X t w) = runningMaximum X (N:NNReal) w) ∧
      ∀ N : ℕ, (∫⁻ w, ENNReal.ofReal ((M N (fun t => X t w))^n) ∂P) ≤
        ENNReal.ofReal ((N:ℝ)^(n+1)) *
          (∫⁻ w, ENNReal.ofReal ((runningMaximum X 1 w)^n) ∂P) := by
  refine ⟨fun N => measurablePathUpperMaximumV1 N,
    fun N => measurable_measurablePathUpperMaximumV1 N, ?_, ?_⟩
  · filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hc N
    have hb := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun t => X t w)
      (fun t => (hc t).1) (fun t => by
        rcases (hc t).2 with h|h
        · subst t; exact ⟨X 0 w,by simp⟩
        · exact h) (N:NNReal)
    exact measurablePathUpperMaximumEqualsGenuineV1 (fun t => X t w) h0
      (fun t => (hc t).1) N hb
  · exact realLevyDeterministicPrefixMomentBoundV1 P X hX n hn
