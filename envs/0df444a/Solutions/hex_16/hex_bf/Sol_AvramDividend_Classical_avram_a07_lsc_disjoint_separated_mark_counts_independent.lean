-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_lsc_disjoint_separated_mark_counts_independent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:27:41.165602+00:00
-- url     : https://prove2.me/submissions/62df72ec-2a2d-44f8-81a2-1a7021f6e1f7

import Theorems.hex_6e.hex_f0.Thm_AvramDividend_Classical_avram_a07_independent_void_indicators_of_union_void_laws
import Theorems.hex_86.hex_08.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_separated_borel_nu_finite
import Mathlib.Probability.Independence.Basic
import Definitions.hex_bc.hex_b7.Def_LevyStochCalc_Poisson_RandomMeasure_F000
import Theorems.hex_62.hex_77.Thm_AvramDividend_Classical_avram_a07_lsc_intrinsic_separated_mark_poisson_law
import Theorems.hex_37.hex_ab.Thm_AvramDividend_Classical_avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
import Theorems.hex_60.hex_ce.Thm_AvramDividend_Classical_avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Distributions.Poisson.Basic
import Theorems.hex_07.hex_70.Thm_AvramDividend_Classical_avram_a27_finite_chronological_prefix_independence_implies_mutual_independence_20261116
import Theorems.hex_da.hex_95.Thm_AvramDividend_Classical_avram_bridge20261123_A77_original_finite_mark_vector_future_independent_past
import Mathlib.Probability.Independence.InfinitePi
import Theorems.hex_fe.hex_32.Thm_AvramDividend_Classical_avram_a07_lsc_finiteband_count_moments_occupancy
import Theorems.hex_65.hex_b2.Thm_AvramDividend_Classical_avram_a07_lsc_finite_mark_grid_coupling
import Theorems.hex_32.hex_3d.Thm_AvramDividend_Classical_avram_a07_independence_of_coordinate_disagreement_limit
import Theorems.hex_a6.hex_e6.Thm_AvramDividend_Classical_avram_a27_original_occupied_Borel_grid_indicator_zero_one_and_card_sum_20261116
open MeasureTheory Measure ProbabilityTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

/-- The intrinsic count on a separated mark band over any shifted deterministic interval
has precisely the extended-natural Poisson law used by LevyStochCalc. -/
private theorem a07_shifted_band_law
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (B : Set ℝ) (hB : MeasurableSet B)
    (j : ℕ) (hSep : B ⊆ Iic (-(1 / ((j : ℝ) + 1)))) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    let r : ℝ≥0∞ := ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν B
    P.map (fun ω => NX ω (Ioc s t ×ˢ B)) =
      LevyStochCalc.Poisson.poissonMeasureENN r.toNNReal ∧
    P {ω | NX ω (Ioc s t ×ˢ B) = 0} =
      ENNReal.ofReal (Real.exp (-r.toReal)) := by
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let r : ℝ≥0∞ := ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν B
  let N : Ω → ℝ≥0∞ := fun ω => NX ω (Ioc s t ×ˢ B)
  let N0 : Ω → ℝ≥0∞ := fun ω => NX ω (Ioc 0 (t-s) ×ˢ B)
  have hShift : P.map N = P.map N0 := by
    have h := avram_p4_s3_interval_h_original_intrinsic_marked_count_stationary_law
      X NX (fun _ => rfl) s (t-s) B hB
    rw [add_tsub_cancel_of_le hst] at h
    exact h
  obtain ⟨K,u,hK,hLaw,hEq,hu⟩ :=
    avram_a07_lsc_intrinsic_separated_mark_poisson_law X (t-s) B hB j hSep
  have hCast : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_of_countable _
  have hPo : P.map N = LevyStochCalc.Poisson.poissonMeasureENN r.toNNReal := by
    rw [hShift,Measure.map_congr hEq]
    have hu' : (u : ℝ≥0∞) = r := hu
    have heq : r.toNNReal = u := by rw [← hu']; simp
    rw [heq,LevyStochCalc.Poisson.poissonMeasureENN,← hLaw.map_eq,
      Measure.map_map hCast hK]
    rfl
  change P.map N = _ ∧ P {ω | N ω = 0} = _
  refine ⟨hPo,?_⟩
  have hNm : Measurable N :=
    (avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
      X s t B hB).mono (𝓕.le _) le_rfl
  change P (N ⁻¹' ({0} : Set ℝ≥0∞)) = _
  rw [← Measure.map_apply hNm (measurableSet_singleton 0),hPo,
    LevyStochCalc.Poisson.poissonMeasureENN,Measure.map_apply hCast (measurableSet_singleton 0)]
  have hPre : (fun n : ℕ => (n : ℝ≥0∞)) ⁻¹' ({0} : Set ℝ≥0∞) = {0} := by
    ext n
    simp
  rw [hPre,poissonMeasure_singleton]
  change ENNReal.ofReal (Real.exp (-(r.toNNReal : ℝ)) *
    (r.toNNReal : ℝ)^0 / (Nat.factorial 0 : ℝ)) = ENNReal.ofReal (Real.exp (-r.toReal))
  simp [ENNReal.toReal]

/-- Occupancy indicators of disjoint separated mark sets in one time interval are independent. -/
private theorem a07_spatial_occupancy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (m j : ℕ) (B : Fin m → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hSep : ∀ i, B i ⊆ Iic (-(1 / ((j : ℝ) + 1))))
    (hDisj : Pairwise fun i k => Disjoint (B i) (B k)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i ω => if NX ω (Ioc s t ×ˢ B i) = 0 then (0 : ℕ) else 1) P := by
  classical
  let : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let M : Ω → Measure ℝ := fun ω => ((NX ω).restrict (Ioc s t ×ˢ univ)).map Prod.snd
  let ν : Measure ℝ := ((t-s : ℝ≥0) : ℝ≥0∞) • X.ν
  have hM (A : Set ℝ) (hA : MeasurableSet A) (ω : Ω) :
      M ω A = NX ω (Ioc s t ×ˢ A) := by
    dsimp only [M]
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA)]
    congr 1
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_prod,mem_univ,and_true]
    tauto
  have hν (A : Set ℝ) : ν A = ((t-s : ℝ≥0) : ℝ≥0∞) * X.ν A := by
    simp [ν,Measure.smul_apply]
  have hEval (i : Fin m) : Measurable (fun ω => M ω (B i)) := by
    simp_rw [hM (B i) (hB i)]
    exact (avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
      X s t (B i) (hB i)).mono (𝓕.le _) le_rfl
  have hFin (i : Fin m) : ν (B i) ≠ ⊤ := by
    rw [hν]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ne_of_lt (avram_p2_a_zero_rate_separated_borel_nu_finite X (B i) (hB i)
        (1 / ((j : ℝ)+1)) (by positivity) (hSep i)))
  have hVoid (S : Finset (Fin m)) :
      P {ω | M ω (⋃ i ∈ S, B i) = 0} =
        ENNReal.ofReal (Real.exp (-(ν (⋃ i ∈ S, B i)).toReal)) := by
    have hA : MeasurableSet (⋃ i ∈ S, B i) :=
      MeasurableSet.biUnion S.countable_toSet (fun i _ => hB i)
    have hAs : (⋃ i ∈ S, B i) ⊆ Iic (-(1 / ((j : ℝ)+1))) := by
      exact iUnion₂_subset fun i _ => hSep i
    simp_rw [hM _ hA,hν]
    exact (a07_shifted_band_law X s t hst _ hA j hAs).2
  have h := avram_a07_independent_void_indicators_of_union_void_laws
    P ν M B hB hEval hDisj hFin hVoid
  simpa only [hM _ (hB _)] using h

/-- All marked count vectors on successive deterministic time cells are independent. -/
private theorem a07_temporal_vector_indep
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (n m : ℕ) (a : ℕ → ℝ≥0) (ha : Monotone a)
    (B : Fin m → Set ℝ) (hB : ∀ j, MeasurableSet (B j)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i : Fin n => fun ω j => NX ω (Ioc (a i.val) (a (i.val+1)) ×ˢ B j)) P := by
  let : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let Y : ℕ → Ω → (Fin m → ℝ≥0∞) := fun i ω j => NX ω (Ioc (a i) (a (i+1)) ×ˢ B j)
  change iIndepFun (fun i : Fin n => Y i.val) P
  have hAdapt (i : ℕ) : Measurable[𝓕 (a (i+1))] (Y i) := by
    have hCoords (j : Fin m) : Measurable[𝓕 (a (i+1))] (fun ω => Y i ω j) :=
      avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
        X (a i) (a (i+1)) (B j) (hB j)
    letI : MeasurableSpace Ω := 𝓕 (a (i+1))
    exact measurable_pi_lambda _ hCoords
  apply avram_a27_finite_chronological_prefix_independence_implies_mutual_independence_20261116
    P n Y
  · intro i hi
    exact (hAdapt i).mono (𝓕.le _) le_rfl
  · intro k hk
    have hPast : Measurable[𝓕 (a k)] (fun ω => fun i : Fin k => Y i.val ω) := by
      have hCoords (i : Fin k) : Measurable[𝓕 (a k)] (Y i.val) :=
        (hAdapt i.val).mono (𝓕.mono (ha (Nat.succ_le_iff.mpr i.isLt))) le_rfl
      letI : MeasurableSpace Ω := 𝓕 (a k)
      exact measurable_pi_lambda _ hCoords
    have hInd := avram_bridge20261123_A77_original_finite_mark_vector_future_independent_past
      X (a k) (a (k+1)-a k) m B hB _ hPast
    have heq : a k + (a (k+1)-a k) = a (k+1) :=
      add_tsub_cancel_of_le (ha (Nat.le_succ k))
    simpa only [Y,NX,heq] using hInd

/-- Independent rows with independent entries give independent column vectors. -/
private theorem a07_column_independence
    {Ω I J E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : I → J → Ω → E) (hZ : ∀ i j, Measurable (Z i j))
    (hRows : iIndepFun (fun i ω j => Z i j ω) P)
    (hRow : ∀ i, iIndepFun (Z i) P) :
    iIndepFun (fun j ω i => Z i j ω) P := by
  have hAll := iIndepFun_uncurry' hZ hRows hRow
  have hSwap : iIndepFun (fun p : J × I => fun ω => Z p.2 p.1 ω) P :=
    hAll.precomp (Equiv.prodComm J I).injective
  let L : J → I → Measure E := fun j i => P.map (Z i j)
  let (j : J) (i : I) : IsProbabilityMeasure (L j i) :=
    isProbabilityMeasure_map (hZ i j).aemeasurable
  let F : Ω → (J × I → E) := fun ω p => Z p.2 p.1 ω
  have hF : Measurable F := measurable_pi_lambda _ fun p => hZ p.2 p.1
  have hFlat : P.map F = Measure.infinitePi (fun p : J × I => L p.1 p.2) :=
    hSwap.map_fun_eq_infinitePi_map (fun p => hZ p.2 p.1)
  let G : Ω → J → I → E := fun ω j i => Z i j ω
  have hG : Measurable G := measurable_pi_lambda _ fun j =>
    measurable_pi_lambda _ fun i => hZ i j
  have hLaw : P.map G = Measure.infinitePi (fun j => Measure.infinitePi (L j)) := by
    change P.map (MeasurableEquiv.curry J I E ∘ F) = _
    rw [← Measure.map_map (MeasurableEquiv.curry J I E).measurable hF,hFlat,
      Measure.infinitePi_map_curry L]
  have hMarg (j : J) : P.map (fun ω i => Z i j ω) = Measure.infinitePi (L j) := by
    change P.map ((fun g : J → I → E => g j) ∘ G) = _
    rw [← Measure.map_map (measurable_pi_apply j) hG,hLaw,
      Measure.infinitePi_map_eval]
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun j => measurable_pi_lambda _ fun i => hZ i j)).2
  change P.map G = _
  rw [hLaw]
  simp_rw [hMarg]

/-- Independent spatial count laws on disjoint separated negative mark sets,
without requiring finite total Lévy intensity. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (T : ℝ≥0) (m j : ℕ) (B : Fin m → Set ℝ)
    (hB : ∀ i, MeasurableSet (B i))
    (hSep : ∀ i, B i ⊆ Iic (-(1 / ((j : ℝ) + 1))))
    (hDisj : Pairwise fun i k => Disjoint (B i) (B k)) :
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
      ((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u, X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
    iIndepFun (fun i ω => NX ω (Ioc 0 T ×ˢ B i)) P := by
  classical
  let : IsProbabilityMeasure P := X.isProbability
  let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω =>
    ((Measure.count.restrict {u : ℝ≥0 |
      0 < u ∧ X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
      (fun u : ℝ≥0 => (u, X.X u ω -
        Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
  let C : Fin m → Ω → ℝ≥0∞ := fun i ω => NX ω (Ioc 0 T ×ˢ B i)
  change iIndepFun C P
  choose K r hK hLaw hEq hr using fun i =>
    avram_a07_lsc_intrinsic_separated_mark_poisson_law X T (B i) (hB i) j (hSep i)
  let δ : ℕ → ℝ≥0 := fun n => T / (n : ℝ≥0)
  let Z : ℕ → Fin m → Ω → ℕ := fun n i ω =>
    ((Finset.range n).filter (fun k : ℕ =>
      NX ω (Ioc ((k : ℝ≥0) * δ n)
        (((k + 1 : ℕ) : ℝ≥0) * δ n) ×ˢ B i) ≠ 0)).card
  have hBad (i : Fin m) : Tendsto (fun n => (P {ω | K i ω ≠ Z n i ω}).toReal)
      atTop (𝓝 (0 : ℝ)) := by
    let L := (X.ν (Iic (-(1 / ((j : ℝ)+1))))).toReal
    have hν : X.ν (B i) < ⊤ :=
      avram_p2_a_zero_rate_separated_borel_nu_finite X (B i) (hB i)
        (1 / ((j : ℝ)+1)) (by positivity) (hSep i)
    have hColl (t : ℝ≥0) : (P {ω | (2 : ℝ) ≤
        (NX ω (Ioc 0 t ×ˢ B i)).toReal}).toReal ≤ ((t : ℝ)*L)^2/2 := by
      obtain ⟨_,_,_,_,hc⟩ :=
        avram_a07_lsc_finiteband_count_moments_occupancy X t (B i) (hB i) j (hSep i) hν
      simpa only [L,ENNReal.toReal_mul,ENNReal.coe_toReal] using hc
    have hCount : ∀ᵐ ω ∂P, (K i ω : ℝ) = (C i ω).toReal := by
      filter_upwards [hEq i] with ω hω
      have hh := congrArg ENNReal.toReal hω
      simpa only [ENNReal.toReal_natCast] using hh.symm
    exact avram_a07_lsc_finite_mark_grid_coupling X T (B i) (hB i)
      (fun y hy => (hSep i hy).trans_lt (neg_lt_zero.mpr (show 0 < (1 : ℝ) / ((j : ℝ)+1) by positivity)))
      hν L hColl (K i) (hK i) hCount
  have hZInd (n : ℕ) : iIndepFun (Z n) P := by
    let a : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * δ n
    have ha : Monotone a := fun k l hkl =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) bot_le
    let D : Fin n → Fin m → Ω → ℝ≥0∞ := fun k i ω =>
      NX ω (Ioc (a k.val) (a (k.val+1)) ×ˢ B i)
    let Y : Fin n → Fin m → Ω → ℕ := fun k i ω => if D k i ω = 0 then 0 else 1
    have hDm (k : Fin n) (i : Fin m) : Measurable (D k i) :=
      (avram_a28_original_physical_Borel_cell_count_filtration_measurable_20261116
        X (a k.val) (a (k.val+1)) (B i) (hB i)).mono (𝓕.le _) le_rfl
    let f : ℝ≥0∞ → ℕ := fun z => if z = 0 then 0 else 1
    have hf : Measurable f :=
      measurable_const.ite (measurableSet_singleton 0) measurable_const
    have hYm (k : Fin n) (i : Fin m) : Measurable (Y k i) := hf.comp (hDm k i)
    have hDrows : iIndepFun (fun k ω i => D k i ω) P :=
      a07_temporal_vector_indep X n m a ha B hB
    let g : (Fin m → ℝ≥0∞) → (Fin m → ℕ) := fun x i => f (x i)
    have hg : Measurable g := measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
    have hYrows : iIndepFun (fun k ω i => Y k i ω) P :=
      hDrows.comp (fun _ => g) (fun _ => hg)
    have hYrow (k : Fin n) : iIndepFun (Y k) P :=
      a07_spatial_occupancy X (a k.val) (a (k.val+1)) (ha (Nat.le_succ _))
        m j B hB hSep hDisj
    have hCols := a07_column_independence P Y hYm hYrows hYrow
    let Sum : (Fin n → ℕ) → ℕ := fun y => ∑ k, y k
    have hSum : Measurable Sum :=
      Finset.measurable_sum _ fun k _ => measurable_pi_apply k
    have hSumInd := hCols.comp (fun _ => Sum) (fun _ => hSum)
    have hCard (i : Fin m) (ω : Ω) : Z n i ω = ∑ k : Fin n, Y k i ω := by
      have hh := (avram_a27_original_occupied_Borel_grid_indicator_zero_one_and_card_sum_20261116
        X T (B i) n).2 ω
      exact hh
    have hFun : Z n = fun i => Sum ∘ (fun ω k => Y k i ω) := by
      funext i ω
      exact hCard i ω
    rw [hFun]
    exact hSumInd
  have hKInd := avram_a07_independence_of_coordinate_disagreement_limit P K Z hZInd hBad
  have hCast : Measurable (fun k : ℕ => (k : ℝ≥0∞)) := measurable_of_countable _
  have hInd := hKInd.comp (fun _ k => (k : ℝ≥0∞)) (fun _ => hCast)
  apply hInd.congr
  intro i
  have he : C i =ᵐ[P] (fun ω => (K i ω : ℝ≥0∞)) := hEq i
  exact he.symm
