-- Prove2me | solution 1 for originalLevyGlobalIntrinsicJumpCountMeanV1_clean3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T19:49:10.327963+00:00
-- url     : https://prove2.me/submissions/4dbc1b88-851c-449e-905e-37a2734309c7

--
-- CLEAN RE-PUBLICATION, THIRD GENERATION (campaign round 59, route B6b).
-- Second generation card : originalLevyGlobalIntrinsicJumpCountMeanV1_clean2
-- Original card          : originalLevyGlobalIntrinsicJumpCountMeanV1_clean
-- Original proof         : submission 28af2d4a-2891-4ed8-be16-70ddfa2bdbbd by WillR (see the second-generation card)
-- Same statement, same mathematics.  Two changes only:
--   (1) this card and its ancestors name the third generation, so that the
--       second-generation decomposition rows are not reproduced;
--   (2) the published preamble no longer names the ORIGINAL module of the
--       chapter-4 exercise45KLS driver.  It names the clean twin
--       (Kyprianou.Ch04.exercise45KLSCanonicalUniformDriverV1_clean), which is the
--       driver the proof actually uses.  The original carried the
--       false-as-typed children in its historical decomposition rows.
-- Attribution: the proof above is the work of WillR.
--

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_2b.hex_53.Thm_originalLevyCountProfileOnBoundedWindowV1_clean3
open MeasureTheory Set
set_option autoImplicit false

private theorem positiveNonzeroWindowsExhaustionV1 :
    let W (n : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) (n : ℝ) ×ˢ {z : ℝ | 1 / ((n : ℝ)+1) < |z|}
    (∀ n, MeasurableSet (W n)) ∧ Monotone W ∧
      (⋃ n, W n) = Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ) := by
  let W (n : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) (n : ℝ) ×ˢ {z : ℝ | 1 / ((n : ℝ)+1) < |z|}
  have hden (n : ℕ) : 0 < (n : ℝ) + 1 := by positivity
  have hmon : Monotone W := by
    intro m n hmn z hz
    have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    have hr : 1 / ((n : ℝ)+1) ≤ 1 / ((m : ℝ)+1) :=
      one_div_le_one_div_of_le (hden m) (by linarith)
    exact ⟨⟨hz.1.1,hz.1.2.trans hmn'⟩,hr.trans_lt hz.2⟩
  refine ⟨fun n => measurableSet_Ioc.prod (measurableSet_lt measurable_const continuous_abs.measurable), hmon, ?_⟩
  ext z
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    refine ⟨hn.1.1,?_⟩
    have ha : 0 < |z.2| := (by positivity : (0 : ℝ) < 1 / ((n : ℝ)+1)).trans hn.2
    simpa using (abs_pos.mp ha)
  · intro h
    have hz : z.2 ≠ 0 := by simpa using h.2
    have hp : 0 < |z.2| := abs_pos.mpr hz
    obtain ⟨n,hn⟩ := exists_nat_gt (max z.1 (1 / |z.2|))
    refine ⟨n,⟨⟨h.1,((le_max_left _ _).trans_lt hn).le⟩,?_⟩⟩
    have hk : 1 / |z.2| < (n : ℝ) + 1 := by linarith [(le_max_right z.1 (1 / |z.2|)).trans_lt hn]
    have hj : 1 < ((n : ℝ) + 1) * |z.2| := (div_lt_iff₀ hp).mp hk
    change 1 / ((n : ℝ)+1) < |z.2|
    exact (div_lt_iff₀ (hden n)).mpr (by rwa [mul_comm])

open MeasureTheory Set Kyprianou.Ch04 LevyStochCalc.Poisson
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
    {Ω : Type} (X L : NNReal → Ω → ℝ) (w : Ω)
    (hx : Measurable (fun t => X t w)) (hl : Measurable (fun t => L t w))
    (ν : Measure ℝ) [SigmaFinite ν] (hν : ν {0} = 0) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)
    pathJumpMeasure X L w (B ∩ S) = pathJumpMeasure X L w B ∧
      referenceIntensity ν (B ∩ S) = referenceIntensity ν B := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)
  have hS : MeasurableSet S := measurableSet_Ioi.prod (measurableSet_singleton 0).compl
  let Z (t : NNReal) := ((t : ℝ), X t w - L t w)
  let D : Set NNReal := {t | 0 < t ∧ X t w ≠ L t w}
  have hZ : Measurable Z := NNReal.continuous_coe.measurable.prodMk (hx.sub hl)
  have hsub : D ⊆ Z ⁻¹' S := by
    intro t ht
    exact ⟨by exact_mod_cast ht.1,by simpa [Z] using sub_ne_zero.mpr ht.2⟩
  change Measure.map Z (Measure.count.restrict D) (B ∩ S) =
    Measure.map Z (Measure.count.restrict D) B ∧
      referenceIntensity ν (B ∩ S) = referenceIntensity ν B
  constructor
  · rw [Measure.map_apply hZ (hB.inter hS), Measure.map_apply hZ hB,
      Measure.restrict_apply ((hB.inter hS).preimage hZ),Measure.restrict_apply (hB.preimage hZ)]
    have he : Z ⁻¹' (B ∩ S) ∩ D = Z ⁻¹' B ∩ D := by
      ext t
      constructor
      · rintro ⟨⟨hb,_⟩,hd⟩; exact ⟨hb,hd⟩
      · rintro ⟨hb,hd⟩; exact ⟨⟨hb,hsub hd⟩,hd⟩
    rw [he]
  · have hTime : (volume : Measure ℝ).restrict (Ici 0) (Ioi 0)ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi.compl]
      have he : (Ioi (0 : ℝ))ᶜ ∩ Ici 0 = {0} := by ext t; simp [le_antisymm_iff,and_comm]
      rw [he]
      simp
    have hz : referenceIntensity ν Sᶜ = 0 := by
      have he : Sᶜ = ((Ioi (0 : ℝ))ᶜ ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ)) := by
        ext z
        simp only [S, Set.mem_compl_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_union, Set.mem_univ, Set.mem_singleton_iff, true_and, and_true]
        tauto
      rw [he, referenceIntensity]
      apply measure_union_null
      · rw [Measure.prod_prod, hTime, zero_mul]
      · rw [Measure.prod_prod, hν, mul_zero]
    have hae : S =ᵐ[referenceIntensity ν] (univ : Set (ℝ × ℝ)) := by
      filter_upwards [show ∀ᵐ z ∂(referenceIntensity ν), z ∈ S from ae_iff.mpr hz] with z hz
      exact propext (iff_true_intro hz)
    exact measure_congr (Filter.EventuallyEq.inter (Filter.EventuallyEq.rfl : B =ᵐ[referenceIntensity ν] B) hae) |>.trans
      (by rw [inter_univ])


open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

private theorem meanMeasureOfSupportedIncreasingExhaustionV1
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) (M : Ω → Measure A) (μ : Measure A)
    (S C : Set A) (B : ℕ → Set A) (hB : ∀ n, MeasurableSet (B n))
    (hC : MeasurableSet C) (hMono : Monotone B) (hCover : (⋃ n, B n) = S)
    (hM : ∀ᵐ w ∂P, M w (C ∩ S) = M w C) (hμ : μ (C ∩ S) = μ C)
    (hMeas : ∀ n, AEMeasurable (fun w => M w (C ∩ B n)) P)
    (hMean : ∀ n, (∫⁻ w, M w (C ∩ B n) ∂P) = μ (C ∩ B n)) :
    (∫⁻ w, M w C ∂P) = μ C := by
  have hCcover : (⋃ n, C ∩ B n) = C ∩ S := by
    rw [← hCover, Set.inter_iUnion]
  have hinc : Monotone (fun n => C ∩ B n) := fun i j hij => Set.inter_subset_inter_right C (hMono hij)
  have hCμ (m : Measure A) : m (C ∩ S) = ⨆ n, m (C ∩ B n) := by
    rw [← hCcover]
    have hdir : Directed (· ⊆ ·) (fun n => C ∩ B n) := hinc.directed_le
    simpa only [lintegral_one, Measure.restrict_apply_univ] using
      (setLIntegral_iUnion_of_directed (μ := m) (fun _ : A => (1 : ENNReal)) hdir)
  rw [← hμ, hCμ μ, ← lintegral_congr_ae hM]
  simp_rw [hCμ]
  rw [lintegral_iSup' hMeas (Filter.Eventually.of_forall (fun w i j hij => measure_mono (hinc hij)))]
  exact iSup_congr hMean


open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false
private theorem physicalPoissonCountAllMeansV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ν : Measure ℝ) [SigmaFinite ν]
    (N : PoissonRandomMeasure.{0,0,0} P ν) (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    (∫⁻ w, N.N w B ∂P) = referenceIntensity ν B := by
  let c := referenceIntensity ν B
  by_cases hc : c = ⊤
  · rw [show referenceIntensity ν B = ⊤ from hc]
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ _w : Ω, (⊤ : ENNReal) ∂P :=
        lintegral_congr_ae (N.infinite_at_infinite_intensity hB hc)
      _ = ⊤ := by simp
  · let k : NNReal := c.toNNReal
    have hm := N.poisson_law hB hc
    have hPo (r : NNReal) :
        (∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure r) = (r : ENNReal) := by
      have he := MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (ProbabilityTheory.integrable_id_poissonMeasure r) (Filter.Eventually.of_forall fun n : ℕ => Nat.cast_nonneg (α := ℝ) n)
      rw [ProbabilityTheory.integral_id_poissonMeasure] at he
      simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal] using he.symm
    calc
      (∫⁻ w, N.N w B ∂P) = ∫⁻ p : ENNReal, p ∂P.map (fun w => N.N w B) :=
        (lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id) (N.measurable_eval hB)).symm
      _ = ∫⁻ n : ℕ, (n : ENNReal) ∂ProbabilityTheory.poissonMeasure k := by
        rw [hm]
        change (∫⁻ p : ENNReal, p ∂(Measure.map (fun n : ℕ => (n : ENNReal))
          (ProbabilityTheory.poissonMeasure k))) = _
        exact lintegral_map (show Measurable (fun p : ENNReal => p) from measurable_id)
          (measurable_of_countable _)
      _ = (k : ENNReal) := hPo k
      _ = referenceIntensity ν B := ENNReal.coe_toNNReal hc


private theorem originalLevyFiniteSeparatedRegionCountMeanV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (T : NNReal) (S : Set ℝ) (hS : MeasurableSet S)
    (hSep : ∃ a : ℝ, 0 < a ∧ S ⊆ {z : ℝ | a < |z|})
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hSub : B ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ S) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w B ∂P) =
        referenceIntensity ν B := by
  let K (w : Ω) := pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w B
  obtain ⟨Ω',m,Q,hQ,N,hN⟩ :=
    originalLevyCountProfileOnBoundedWindowV1_clean3 (I := Unit) P X b sigma2 ν hX hTrip T
  letI : MeasurableSpace Ω' := m
  letI : IsProbabilityMeasure Q := hQ
  have hEq := hN S hS hSep (fun _ : Unit => B) (fun _ => hB) (fun _ => hSub)
  have hEval : Measurable (fun f : Unit → ENNReal => f ()) := measurable_pi_apply ()
  let L (t : NNReal) (w : Ω) := Function.leftLim (fun s => X s w) t
  have hmL0 : Measurable (L 0) := by
    have hEq : L 0 = X 0 := funext hL0
    rw [hEq]; exact hX.1 0
  have hK : AEMeasurable K P := intrinsicJumpCountAEMeasurableAllPathsV1
    P X L hX.1 hmL0 hR hL B hB
  have hKP : AEMeasurable (fun w (_ : Unit) => K w) P :=
    aemeasurable_pi_lambda _ (fun _ => hK)
  have hNP : Measurable (fun w (_ : Unit) => N.N w B) :=
    measurable_pi_lambda _ (fun _ => N.measurable_eval hB)
  calc
    _ = ∫⁻ f : Unit → ENNReal, f () ∂(P.map (fun w _ => K w)) :=
      (lintegral_map' hEval.aemeasurable hKP).symm
    _ = ∫⁻ f : Unit → ENNReal, f () ∂(Q.map (fun w _ => N.N w B)) := by rw [hEq]
    _ = ∫⁻ w, N.N w B ∂Q := lintegral_map hEval hNP
    _ = referenceIntensity ν B := physicalPoissonCountAllMeansV1 Q ν N B hB


open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (hmR : ∀ w, Measurable (fun t => X t w))
    (hmL : ∀ w, Measurable (fun t => Function.leftLim (fun s => X s w) t))
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w C ∂P) =
        referenceIntensity ν C := by
  let L (t : NNReal) (w : Ω) := Function.leftLim (fun s => X s w) t
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ ({0}ᶜ : Set ℝ)
  let Z (n : ℕ) : Set ℝ := {z : ℝ | 1 / ((n : ℝ)+1) < |z|}
  let W (n : ℕ) : Set (ℝ × ℝ) := Ioc (0 : ℝ) (n : ℝ) ×ˢ Z n
  have hZ (n : ℕ) : MeasurableSet (Z n) := measurableSet_lt measurable_const continuous_abs.measurable
  obtain ⟨hW,hMon,hCover⟩ := positiveNonzeroWindowsExhaustionV1
  have hSup (w : Ω) := intrinsicAndReferenceJumpMeasuresOnPositiveNonzeroSupportV1
    X L w (hmR w) (hmL w) ν hTrip.1 C hC
  have hmL0 : Measurable (L 0) := by
    rw [show L 0 = X 0 from funext hL0]
    exact hX.1 0
  refine meanMeasureOfSupportedIncreasingExhaustionV1 P (pathJumpMeasure X L)
    (referenceIntensity ν) S C W hW hC hMon hCover
      (Filter.Eventually.of_forall (fun w => (hSup w).1)) ?_ ?_ ?_
  · obtain ⟨w⟩ := (show Nonempty Ω from nonempty_of_isProbabilityMeasure P)
    exact (hSup w).2
  · intro n
    exact intrinsicJumpCountAEMeasurableAllPathsV1 P X L hX.1 hmL0 hR hL _ (hC.inter (hW n))
  · intro n
    exact originalLevyFiniteSeparatedRegionCountMeanV1 P X b sigma2 ν hX hTrip hR hL hL0
      (n : NNReal) (Z n) (hZ n) ⟨_, by positivity, subset_rfl⟩ _
      (hC.inter (hW n)) (by simpa [W] using (Set.inter_subset_right : C ∩ W n ⊆ W n))
