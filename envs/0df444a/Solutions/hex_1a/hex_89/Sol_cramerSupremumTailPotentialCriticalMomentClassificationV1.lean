-- Prove2me | solution 1 for cramerSupremumTailPotentialCriticalMomentClassificationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:53:53.768588+00:00
-- url     : https://prove2.me/submissions/68e5c456-3f93-4619-a016-676246474759

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_8c.hex_a2.Thm_Kyprianou_Ch03_rawEsscherPastFactorV1
import Theorems.hex_49.hex_07.Thm_AvramDividend_Classical_nat_positive_martingale_finite_grid_maximal_unit_bound
import Definitions.hex_a8.hex_98.Def_PerfCorrMSQ_NaturalFiltration
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_01.hex_e1.Thm_unitCramerExponentialMomentAtAllLevyTimesV1
import Theorems.hex_cf.hex_34.Thm_criticalExponentialMomentOfDominatingSupremumDivergesV1
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06 Kyprianou.Ch03
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (ν : ℝ) (hν : 0 < ν) (hOne : (∫ w, Real.exp (ν * X 1 w) ∂P) = 1)
    (U : Measure ℝ) [IsFiniteMeasure U] (hS : U (Iio 0) = 0)
    (q : ℝ) (hq : 0 < q)
    (hTail : ∀ x : ℝ, 0 ≤ x → P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
      ENNReal.ofReal q * U (Ioi x)) :
    (∀ h : ℝ, 0 < h → (∫⁻ y, ENNReal.ofReal (Real.exp (-(-ν+h)*y)) ∂U) ≠ ⊤) ∧
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(-ν)*y)) ∂U) = ⊤ := by
  have cramerFiniteGridStrictUpperCrossingHasExponentialBoundV1
      {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (ν : ℝ) (hν : 0 < ν)
      (hU : ∀ t : NNReal, Integrable (fun w => Real.exp (ν * X t w)) P ∧
        (∫ w, Real.exp (ν * X t w) ∂P) = 1)
      (g : ℕ → NNReal) (hg : Monotone g) (n : ℕ) (x : ℝ) :
      P {w | ∃ j : ℕ, j ≤ n ∧ x < X (g j) w} ≤ ENNReal.ofReal (Real.exp (-ν*x)) := by
    obtain ⟨Y,hY,hYm,hEq⟩ := Kyprianou.Ch06.Bridges.realLevyProcessToLeanLevyAEV1 P X hX
    let Z (j : ℕ) (w : Ω) := Real.exp (ν*Y (g j) w)
    have hU' (t : NNReal) : Integrable (esscherDensity Y ν 0 t) P ∧
          (∫ w, esscherDensity Y ν 0 t w ∂P) = 1 := by
      have h := hEq.mono fun w hw => show (fun z => Real.exp (ν*X t z)) w = esscherDensity Y ν 0 t w by
        simp [esscherDensity,hw t]
      exact ⟨(hU t).1.congr h, (integral_congr_ae h).symm.trans (hU t).2⟩
    have hNatLe (t : NNReal) : PerfCorrMSQ.natFiltr Y t ≤ m :=
      iSup₂_le fun v _ => (hYm v).comap_le
    have hNatMono : Monotone (PerfCorrMSQ.natFiltr Y) := by
      intro s t hst
      exact iSup₂_le fun v hv => le_iSup₂_of_le v (hv.trans hst) le_rfl
    let G : Filtration ℕ m := ⟨fun j => PerfCorrMSQ.natFiltr Y (g j), hNatMono.comp hg, fun j => hNatLe (g j)⟩
    have hZM (j : ℕ) : Measurable[G j] (Z j) := by
      have hh : Measurable[PerfCorrMSQ.natFiltr Y (g j)] (Y (g j)) :=
        measurable_iff_comap_le.mpr (le_iSup₂_of_le _ le_rfl le_rfl)
      exact (hh.const_mul ν).exp
    have hE (j : ℕ) : esscherDensity Y ν 0 (g j) = Z j := by
      funext w
      simp [esscherDensity,Z]
    have hZI (j : ℕ) : Integrable (Z j) P := by simpa only [hE] using (hU' (g j)).1
    have hZ1 (j : ℕ) : (∫ w, Z j w ∂P) = 1 := by simpa only [hE] using (hU' (g j)).2
    have hZMart : Martingale Z G P := by
      constructor
      · exact fun j => (hZM j).stronglyMeasurable
      · intro i j hij
        symm
        apply ae_eq_condExp_of_forall_setIntegral_eq (G.le i) (hZI j)
        · exact fun _ _ _ => (hZI i).integrableOn
        · intro B hB _
          have hBM := G.le i B hB
          simpa only [hE,integral_indicator hBM] using
            (rawEsscherPastFactorV1 P Y hY ν hYm 0 hU' (g i) (g j) (hg hij) B hB).symm
        · exact (hZM i).stronglyMeasurable.aestronglyMeasurable
    let a : NNReal := ⟨Real.exp (ν*x),Real.exp_nonneg _⟩
    have hLim := AvramDividend.Classical.nat_positive_martingale_finite_grid_maximal_unit_bound
      (μ := P) (𝓕 := G) Z hZMart (fun j w => Real.exp_nonneg _) hZ1 a n
    let A : Set Ω := {w | ∃ j : ℕ, j ≤ n ∧ x < X (g j) w}
    let A' : Set Ω := {w | ∃ j : ℕ, j ≤ n ∧ x < Y (g j) w}
    have hAA : A =ᵐ[P] A' := by
      filter_upwards [hEq] with w hw
      change (∃ j : ℕ, j ≤ n ∧ x < X (g j) w) = (∃ j : ℕ, j ≤ n ∧ x < Y (g j) w)
      simp only [hw]
    let J : Set Ω := {w | (a : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => Z k w)}
    have hSub : A' ⊆ J := by
      rintro w ⟨j,hj,hx⟩
      change (a : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => Z k w)
      have ha : (a:ℝ) ≤ Z j w := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le hν.le)
      exact ha.trans (Finset.le_sup' (fun k => Z k w) (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)))
    have hAl : (a:ENNReal) * P A' ≤ 1 := by
      calc
        _ ≤ (a:ENNReal) * P J := by gcongr
        _ ≤ _ := hLim
    change P A ≤ ENNReal.ofReal (Real.exp (-ν*x))
    rw [measure_congr hAA]
    have hAeq : (a:ENNReal) = ENNReal.ofReal (Real.exp (ν*x)) := by
      change (a:ENNReal) = ENNReal.ofReal (a:ℝ)
      rw [ENNReal.ofReal_coe_nnreal]
    have hA0 : (a : ENNReal) ≠ 0 := by rw [hAeq]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hA1 : (a : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    calc
      P A' = (a:ENNReal)⁻¹ * ((a:ENNReal) * P A') := by
        rw [← mul_assoc,ENNReal.inv_mul_cancel hA0 hA1,one_mul]
      _ ≤ (a:ENNReal)⁻¹ * 1 := by gcongr
      _ = _ := by
        rw [mul_one,hAeq,← ENNReal.ofReal_inv_of_pos (Real.exp_pos _),← Real.exp_neg]
        congr 2
        ring

  have cramerStrictPassageHasExponentialUpperBoundV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (ν : ℝ) (hν : 0 < ν)
      (hU : ∀ t : NNReal, Integrable (fun w => Real.exp (ν * X t w)) P ∧
        (∫ w, Real.exp (ν * X t w) ∂P) = 1) (x : ℝ) (hx : 0 ≤ x) :
      P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} ≤
        ENNReal.ofReal (Real.exp (-ν*x)) := by
    let c := ENNReal.ofReal (Real.exp (-ν*x))
    let g (K : NNReal) (m j : ℕ) : NNReal := (j : NNReal)*K/(2:NNReal)^m
    have hMono (K : NNReal) (m : ℕ) : Monotone (g K m) := by
      intro i j hij
      dsimp [g]
      gcongr
    let F (K : NNReal) (m : ℕ) : Set Ω := {w | ∃ j : ℕ, j ≤ 2^m ∧ x < X (g K m j) w}
    have hF (K : NNReal) : Monotone (F K) := by
      apply monotone_nat_of_le_succ
      intro m w hw
      rcases hw with ⟨j,hj,hxj⟩
      refine ⟨2*j,by rw [pow_succ']; omega,?_⟩
      have he : g K (m+1) (2*j) = g K m j := by
        dsimp only [g]
        push_cast
        rw [pow_succ']
        field_simp
      rwa [he]
    have hFB (K : NNReal) (m : ℕ) : P (F K m) ≤ c :=
      cramerFiniteGridStrictUpperCrossingHasExponentialBoundV1 P X hX ν hν hU
        (g K m) (hMono K m) (2^m) x
    have hFU (K : NNReal) : P (⋃ m : ℕ, F K m) ≤ c :=
      le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop (hF K)) (Eventually.of_forall (hFB K))
    let B (K : NNReal) : Set Ω := {w | ∃ t : NNReal, 0 < t ∧ t < K ∧ x < X t w}
    have hB (K : NNReal) (hK : 0 < K) : P (B K) ≤ c := by
      have hSub : ∀ᵐ w ∂P, w ∈ B K → w ∈ (⋃ m : ℕ, F K m) := by
        filter_upwards [hX.2.2.2.2] with w hw hBw
        rcases hBw with ⟨t,ht,htK,hXt⟩
        have hv : ∀ᶠ s in nhdsWithin t (Ici t), x < X s w :=
          (hw t).1.tendsto (eventually_gt_nhds hXt)
        obtain ⟨ε,hε,hδ⟩ := Metric.mem_nhdsWithin_iff.mp hv
        have hKr : (0:ℝ) < K := by exact_mod_cast hK
        let j (m : ℕ) := ⌊((t:ℝ)/(K:ℝ))*(2:ℝ)^m⌋₊ + 1
        have hj (m : ℕ) : j m ≤ 2^m := by
          have hfrac : (t:ℝ)/(K:ℝ) < 1 := (div_lt_one hKr).mpr (by exact_mod_cast htK)
          have hj' : ((t:ℝ)/(K:ℝ))*(2:ℝ)^m < ((2^m:ℕ):ℝ) := by
            push_cast
            linarith [mul_lt_mul_of_pos_right hfrac (by positivity : 0 < (2:ℝ)^m)]
          exact (Nat.floor_lt (by positivity)).mpr hj'
        have hq (m : ℕ) : (t:ℝ) < (g K m (j m):ℝ) ∧
            (g K m (j m):ℝ) ≤ (t:ℝ)+(K:ℝ)/(2:ℝ)^m := by
          change (t:ℝ) < (j m:ℝ)*(K:ℝ)/(2:ℝ)^m ∧
            (j m:ℝ)*(K:ℝ)/(2:ℝ)^m ≤ (t:ℝ)+(K:ℝ)/(2:ℝ)^m
          have htwo : (0:ℝ) < (2:ℝ)^m := by positivity
          have hident : (((t:ℝ)/(K:ℝ))*(2:ℝ)^m)*(K:ℝ) = (t:ℝ)*(2:ℝ)^m := by
            field_simp <;> ring
          have hlo : ((t:ℝ)/(K:ℝ))*(2:ℝ)^m < (j m:ℝ) := by
            dsimp only [j]
            push_cast
            exact Nat.lt_floor_add_one _
          have hhi : (j m:ℝ) ≤ ((t:ℝ)/(K:ℝ))*(2:ℝ)^m + 1 := by
            dsimp only [j]
            push_cast
            linarith [Nat.floor_le (show 0 ≤ ((t:ℝ)/(K:ℝ))*(2:ℝ)^m by positivity)]
          constructor
          · rw [lt_div_iff₀ htwo]
            linarith [mul_lt_mul_of_pos_right hlo hKr]
          · rw [div_le_iff₀ htwo]
            have hb : ((t:ℝ)+(K:ℝ)/(2:ℝ)^m)*(2:ℝ)^m = (t:ℝ)*(2:ℝ)^m+K := by
              field_simp <;> ring
            rw [hb]
            linarith [mul_le_mul_of_nonneg_right hhi hKr.le]
        have hGeom : Tendsto (fun m : ℕ => (K:ℝ)/(2:ℝ)^m) atTop (𝓝 0) := by
          have hGeom' : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          simpa [div_eq_mul_inv,one_div,inv_pow] using hGeom'.const_mul (K:ℝ)
        obtain ⟨m,hm⟩ := (hGeom.eventually (gt_mem_nhds hε)).exists
        apply Set.mem_iUnion.mpr
        refine ⟨m,j m,hj m,?_⟩
        have hsle : t ≤ g K m (j m) := by exact_mod_cast (hq m).1.le
        apply hδ
        refine ⟨?_,hsle⟩
        change dist (g K m (j m)) t < ε
        rw [NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hq m).1.le)]
        linarith [(hq m).2]
      exact (measure_mono_ae hSub).trans (hFU K)
    let C (n : ℕ) := B ((n:NNReal)+1)
    have hCM : Monotone C := by
      intro n m hnm w hw
      rcases hw with ⟨t,ht,ht',hxt⟩
      exact ⟨t,ht,ht'.trans_le (by exact_mod_cast Nat.succ_le_succ hnm),hxt⟩
    have hCB : P (⋃ n : ℕ, C n) ≤ c :=
      le_of_tendsto (MeasureTheory.tendsto_measure_iUnion_atTop hCM)
        (Eventually.of_forall fun n => hB _ (by positivity))
    refine (measure_mono ?_).trans hCB
    intro w hw
    change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ at hw
    have h' : ∃ t : NNReal, 0 < t ∧ x < X t w := by
      by_contra! hn
      apply hw
      apply top_unique
      apply le_sInf
      rintro _ ⟨t,ht,rfl⟩
      exact False.elim ((not_lt_of_ge (hn t ht.1)) ht.2.2)
    obtain ⟨t,ht,hxt⟩ := h'
    obtain ⟨n,hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n,t,ht,hn.trans_lt (by simp),hxt⟩
  have unkilledPassageUnionOfIncreasingFiniteSupremaV1
      {Omega : Type} (X : NNReal → Omega → ℝ) (w : Omega)
      (h0 : X 0 w = 0)
      (hBdd : ∀ r : NNReal, BddAbove ((fun s => X s w) '' Icc 0 r))
      (T : Nat → NNReal) (hTm : Monotone T) (hTC : ∀ r : NNReal, ∃ n, r ≤ T n)
      (x : ℝ) (hx : 0 ≤ x) :
      (Monotone (fun n => runningMaximum X (T n) w)) ∧
        (Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ↔
          ∃ n, x < runningMaximum X (T n) w) := by
    have hT (r : NNReal) : ((fun s => X s w) '' Icc 0 r).Nonempty :=
      ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩
    constructor
    · intro n m hnm
      unfold runningMaximum
      exact csSup_le_csSup (hBdd (T m)) (hT (T n)) (image_mono (Icc_subset_Icc_right (hTm hnm)))
    · change sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
        {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≠ ⊤ ↔ _
      constructor
      · intro h
        have hn : {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}.Nonempty := by
          by_contra! he
          rw [he,image_empty,sInf_empty] at h
          exact h rfl
        obtain ⟨r,hr⟩ := hn
        obtain ⟨n,hn⟩ := hTC r
        exact ⟨n,hr.2.2.trans_le (le_csSup (hBdd (T n)) ⟨r,⟨zero_le,hn⟩,rfl⟩)⟩
      · rintro ⟨n,hn⟩
        obtain ⟨v,⟨r,hr,rfl⟩,hv⟩ := exists_lt_of_lt_csSup (hT (T n)) hn
        have hR : 0 < r := by
          by_contra! h
          have he : r = 0 := le_antisymm h zero_le
          change x < X r w at hv
          rw [he,h0] at hv
          exact (not_lt_of_ge hx) hv
        have he : sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
          {t : NNReal | 0 < t ∧ (t : WithTop NNReal) < ⊤ ∧ x < X t w}) ≤ (r : WithTop NNReal) :=
          sInf_le ⟨r,⟨hR,WithTop.coe_lt_top _,hv⟩,rfl⟩
        exact (he.trans_lt (WithTop.coe_lt_top _)).ne

  have finiteMeasurableUltimateSupremumRepresentsStrictPassageV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
      (hDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot) :
      ∃ M : Ω → ℝ, Measurable M ∧ (∀ w, 0 ≤ M w) ∧
        (∀ᵐ w ∂P, ∀ t : NNReal, X t w ≤ M w) ∧
        ∀ x : ℝ, 0 ≤ x → ∀ᵐ w ∂P,
          (Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w ↔ x < M w) := by
    classical
    let T (n : ℕ) : NNReal := n
    have hT : Monotone T := fun n m hn => by
      change (n : NNReal) ≤ (m : NNReal)
      exact_mod_cast hn
    have hTC : ∀ t : NNReal, ∃ n : ℕ, t ≤ T n := exists_nat_ge
    let A (n : ℕ) (w : Ω) := runningMaximum X (T n) w
    have hA (n : ℕ) : AEMeasurable (A n) P :=
      Kyprianou.Ch06.Bridges.randomMaximumAEMeasurableAllTimesV2 P X hX (fun _ => T n) aemeasurable_const
    let f (n : ℕ) := (hA n).mk (A n)
    let r (w : Ω) : ENNReal := ⨆ n : ℕ, ENNReal.ofReal (f n w)
    let M (w : Ω) := (r w).toReal
    have hm : Measurable M := ENNReal.measurable_toReal.comp
      (Measurable.iSup fun n => (hA n).measurable_mk.ennreal_ofReal)
    have he : ∀ᵐ w ∂P, ∀ n : ℕ, A n w = f n w :=
      ae_all_iff.mpr (fun n => (hA n).ae_eq_mk)
    have hf : ∀ᵐ w ∂P, (∀ t : NNReal, BddAbove ((fun s => X s w) '' Icc 0 t)) ∧
        (∀ t : NNReal, X t w ≤ M w) ∧ r w ≠ ⊤ := by
      filter_upwards [hDown,he,hX.2.2.2.2] with w hw hww hpw
      have hLoc (t : NNReal) : BddAbove ((fun s => X s w) '' Icc 0 t) := by
        obtain ⟨b,hb⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => X s w)
          (fun u => (hpw u).1) (fun u => by
            rcases (hpw u).2 with h | h
            · subst u; exact ⟨X 0 w,by simp⟩
            · exact h) t
        exact ⟨b,fun y ⟨u,hu,hy⟩ => hy ▸ hb ⟨⟨u,hu⟩,rfl⟩⟩
      obtain ⟨a,ha⟩ := Filter.eventually_atTop.mp
        (hw.eventually (Filter.eventually_atBot.2 ⟨(0:ℝ),fun _ h => h⟩))
      obtain ⟨b,hb⟩ := hLoc a
      let c := max b (0:ℝ)
      have hAll (t : NNReal) : X t w ≤ c := by
        by_cases ht : t ≤ a
        · exact (hb ⟨t,⟨zero_le,ht⟩,rfl⟩).trans (le_max_left _ _)
        · exact (ha t (le_of_not_ge ht)).trans (le_max_right _ _)
      have hr (n : ℕ) : A n w ≤ c := by
        change sSup ((fun s => X s w) '' Icc 0 (T n)) ≤ c
        exact csSup_le ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩ (by rintro _ ⟨v,hv,rfl⟩; exact hAll v)
      have hrfin : r w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun n =>
        ENNReal.ofReal_le_ofReal ((hww n) ▸ hr n))
      refine ⟨hLoc,?_,hrfin⟩
      intro t
      obtain ⟨n,hn⟩ := hTC t
      have hh : X t w ≤ A n w := le_csSup (hLoc (T n)) ⟨t,⟨zero_le,hn⟩,rfl⟩
      by_cases ht : 0 ≤ X t w
      · have hle : ENNReal.ofReal (X t w) ≤ r w :=
          (ENNReal.ofReal_le_ofReal (hh.trans_eq (hww n))).trans (le_iSup (fun n : ℕ => ENNReal.ofReal (f n w)) n)
        simpa only [ENNReal.toReal_ofReal ht,M] using ENNReal.toReal_mono hrfin hle
      · exact (le_of_not_ge ht).trans ENNReal.toReal_nonneg
    refine ⟨M,hm,fun _ => ENNReal.toReal_nonneg,hf.mono (fun _ h => h.2.1),?_⟩
    intro x hx
    filter_upwards [hf,he,hX.2.1] with w hw hww h0
    rw [(unkilledPassageUnionOfIncreasingFiniteSupremaV1 X w h0 hw.1 T hT hTC x hx).2]
    have hxR : x < M w ↔ ENNReal.ofReal x < r w := by
      rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hw.2.2, ENNReal.toReal_ofReal hx]
    rw [hxR]
    change (∃ n, x < A n w) ↔ ENNReal.ofReal x < ⨆ n : ℕ, ENNReal.ofReal (f n w)
    rw [lt_iSup_iff]
    simp only [hww,ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx]
  have positivePartUltimateMaximumLawFromPassageTailV1
      {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : NNReal → Ω → ℝ) (M : Ω → ℝ) (hM : Measurable M)
      (hPass : ∀ x : ℝ, 0 ≤ x → ∀ᵐ w ∂P,
        (Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w ↔ x < M w))
      (U : Measure ℝ) [IsFiniteMeasure U] (q : ℝ) :
      (P.map M).restrict (Ioi 0) = (ENNReal.ofReal q • U).restrict (Ioi 0)
      ∨ ¬ (∀ x : ℝ, 0 ≤ x →
        P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
          ENNReal.ofReal q * U (Ioi x)) := by
    classical
    by_cases hTail : ∀ x : ℝ, 0 ≤ x →
        P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
          ENNReal.ofReal q * U (Ioi x)
    · left
      let V := (P.map M).restrict (Ioi (0:ℝ))
      let W := (ENNReal.ofReal q • U).restrict (Ioi (0:ℝ))
      have hMtail (x : ℝ) (hx : 0 ≤ x) : P.map M (Ioi x) = (ENNReal.ofReal q • U) (Ioi x) := by
        rw [Measure.map_apply hM measurableSet_Ioi,Measure.smul_apply,smul_eq_mul,← hTail x hx]
        apply measure_congr
        filter_upwards [hPass x hx] with w hw
        exact propext hw.symm
      have hTailR (x : ℝ) : V (Ioi x) = W (Ioi x) := by
        rw [show V = _ from rfl,show W = _ from rfl,
          Measure.restrict_apply measurableSet_Ioi,Measure.restrict_apply measurableSet_Ioi]
        by_cases hx : 0 ≤ x
        · rw [inter_eq_left.mpr (Ioi_subset_Ioi hx)]
          exact hMtail x hx
        · rw [inter_eq_right.mpr (Ioi_subset_Ioi (le_of_not_ge hx))]
          exact hMtail 0 le_rfl
      have hUniv : V univ = W univ := by
        have h₀ := hTailR 0
        simpa only [V,W,Measure.restrict_apply measurableSet_Ioi,
          Measure.restrict_apply MeasurableSet.univ,inter_self,univ_inter] using h₀
      have hVfinite : V univ ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top (P.map M) univ)
        (Measure.restrict_le_self _)
      have hWfinite : W univ ≠ ⊤ := by rwa [← hUniv]
      letI : IsFiniteMeasure V := ⟨lt_top_iff_ne_top.mpr hVfinite⟩
      letI : IsFiniteMeasure W := ⟨lt_top_iff_ne_top.mpr hWfinite⟩
      apply Measure.ext_of_Iic V W
      intro x
      rw [← compl_Ioi,measure_compl measurableSet_Ioi (measure_ne_top V _),
        measure_compl measurableSet_Ioi (measure_ne_top W _),hUniv,hTailR]
    · exact Or.inr hTail
  have exponentialTailBoundImpliesFiniteSubcriticalExtendedMomentsV1
      (U : Measure ℝ) [IsFiniteMeasure U] (hs : U (Iio 0) = 0)
      (C : ENNReal) (hC : C ≠ ⊤) (ν : ℝ) (hν : 0 < ν)
      (hTail : ∀ x : ℝ, 0 ≤ x → U (Ioi x) ≤ C * ENNReal.ofReal (Real.exp (-ν*x)))
      (θ : ℝ) (hθν : θ < ν) :
      (∫⁻ y, ENNReal.ofReal (Real.exp (θ*y)) ∂U) ≠ ⊤ := by
    let F (y : ℝ) := ENNReal.ofReal (Real.exp (θ*y))
    have hSupp : ∀ᵐ y ∂U, 0 ≤ y := by
      rw [ae_iff]
      rw [show {y : ℝ | ¬ 0 ≤ y} = Iio (0:ℝ) from by ext y; simp]
      exact hs
    by_cases hθ : θ ≤ 0
    · have hb : (∫⁻ y, F y ∂U) ≤ U univ := by
        rw [← lintegral_one]
        apply lintegral_mono_ae
        filter_upwards [hSupp] with y hy
        exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ hy))).trans_eq ENNReal.ofReal_one
      exact ne_top_of_le_ne_top (measure_ne_top U _) hb
    · have hθp : 0 < θ := lt_of_not_ge hθ
      let B (n : ℕ) := Ioc (n:ℝ) ((n:ℝ)+1)
      let j (n : ℕ) : ℝ := (n:ℝ)
      have hj : Monotone j := fun _ _ h => Nat.cast_le.mpr h
      have hNo : ¬ BddAbove (Set.range j) := by
        rintro ⟨R,hR⟩
        obtain ⟨n,hn⟩ := exists_nat_gt R
        exact hn.not_ge (hR (Set.mem_range_self n))
      have hUnion : (⋃ n : ℕ, B n) = Ioi (0:ℝ) := by
        have he := iUnion_Ioc_map_succ_eq_Ioi (f := j) (fun n => hj (Nat.zero_le n)) hNo
        change (⋃ n : ℕ, Ioc (j n) (j (n+1))) = Ioi (j 0) at he
        simpa only [B,j,Nat.cast_zero,Nat.cast_succ] using he
      have hDis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
        have hh := hj.pairwise_disjoint_on_Ioc_succ
        change Pairwise (fun i k : ℕ => Disjoint (Ioc (j i) (j (i+1))) (Ioc (j k) (j (k+1)))) at hh
        simpa only [B,j,Nat.cast_succ] using hh
      let p := ENNReal.ofReal (Real.exp (θ-ν))
      have hp : p < 1 :=
        ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (sub_neg.mpr hθν))
      let D := C * ENNReal.ofReal (Real.exp θ)
      have hBd (n : ℕ) : (∫⁻ y in B n, F y ∂U) ≤ D * p^n := by
        have hUset : U (B n) ≤ C * ENNReal.ofReal (Real.exp (-ν*(n:ℝ))) :=
          (measure_mono fun _ hy => hy.1).trans (hTail _ (by positivity))
        have hpoint : ∀ᵐ y ∂U.restrict (B n), F y ≤ ENNReal.ofReal (Real.exp (θ*((n:ℝ)+1))) := by
          filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (B n))] with y hy
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hθp.le))
        calc
          _ ≤ ∫⁻ _ : ℝ in B n, ENNReal.ofReal (Real.exp (θ*((n:ℝ)+1))) ∂U := lintegral_mono_ae hpoint
          _ = ENNReal.ofReal (Real.exp (θ*((n:ℝ)+1))) * U (B n) := by rw [lintegral_const, Measure.restrict_apply_univ]
          _ ≤ ENNReal.ofReal (Real.exp (θ*((n:ℝ)+1))) * (C * ENNReal.ofReal (Real.exp (-ν*(n:ℝ)))) := by gcongr
          _ = D * p^n := by
            unfold D p
            rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
            rw [show θ*((n:ℝ)+1) = θ*(n:ℝ)+θ by ring,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
            have he : ENNReal.ofReal (Real.exp (θ*(n:ℝ))) * ENNReal.ofReal (Real.exp (-ν*(n:ℝ))) =
                ENNReal.ofReal (Real.exp ((n:ℝ)*(θ-ν))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
              congr 2
              ring
            calc
              _ = C * ENNReal.ofReal (Real.exp θ) *
                  (ENNReal.ofReal (Real.exp (θ*(n:ℝ))) * ENNReal.ofReal (Real.exp (-ν*(n:ℝ)))) := by ac_rfl
              _ = _ := by rw [he]
      have hPos : (∫⁻ y in Ioi (0:ℝ), F y ∂U) ≠ ⊤ := by
        have hle : (∫⁻ y in Ioi (0:ℝ), F y ∂U) ≤ D * (1-p)⁻¹ := by
          rw [← hUnion,lintegral_iUnion (fun _ => measurableSet_Ioc) hDis F,
            ← ENNReal.tsum_geometric,← ENNReal.tsum_mul_left]
          exact ENNReal.tsum_le_tsum hBd
        exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp).ne')) hle
      have hComp : (∫⁻ y in (Ioi (0:ℝ))ᶜ, F y ∂U) ≠ ⊤ := by
        have hb : (∫⁻ y in (Ioi (0:ℝ))ᶜ, F y ∂U) ≤ U ((Ioi (0:ℝ))ᶜ) := by
          rw [← Measure.restrict_apply_univ,← lintegral_one]
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem ((measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))).compl)] with y hy
          have hy' : y ≤ 0 := by simpa only [mem_compl_iff,mem_Ioi,not_lt] using hy
          exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos hθp.le hy'))).trans_eq ENNReal.ofReal_one
        exact ne_top_of_le_ne_top (measure_ne_top U _) hb
      change (∫⁻ y, F y ∂U) ≠ ⊤
      rw [← lintegral_add_compl F measurableSet_Ioi]
      exact ENNReal.add_ne_top.mpr ⟨hPos,hComp⟩
  have hUnit := unitCramerExponentialMomentAtAllLevyTimesV1 P X hX ν hOne
  let c := ENNReal.ofReal q
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hcf : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hT (x : ℝ) (hx : 0 ≤ x) : U (Ioi x) ≤ c⁻¹ * ENNReal.ofReal (Real.exp (-ν*x)) := by
    have hXtail := cramerStrictPassageHasExponentialUpperBoundV1 P X hX ν hν hUnit x hx
    rw [hTail x hx] at hXtail
    calc
      U (Ioi x) = c⁻¹ * (c * U (Ioi x)) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hc hcf,one_mul]
      _ ≤ _ := by gcongr
  constructor
  · intro h hh
    exact exponentialTailBoundImpliesFiniteSubcriticalExtendedMomentsV1 U hS c⁻¹
      (ENNReal.inv_ne_top.mpr hc) ν hν hT (-(-ν+h)) (by linarith)
  · simp only [neg_neg]
    obtain ⟨M,hM,hM0,hMD,hPass⟩ := finiteMeasurableUltimateSupremumRepresentsStrictPassageV1 P X hX hDown
    have hDownN : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => X (n:NNReal) w) atTop atBot := by
      filter_upwards [hDown] with w hw
      exact hw.comp tendsto_natCast_atTop_atTop
    have hCrit := criticalExponentialMomentOfDominatingSupremumDivergesV1 P
      (fun n : ℕ => X (n:NNReal)) M hM.aemeasurable
      (fun n => (hX.1 (n:NNReal)).aemeasurable)
      (hMD.mono (fun _ hw n => hw (n:NNReal))) hDownN ν hν
      (fun n => (hUnit (n:NNReal)).2)
    have hE := (positivePartUltimateMaximumLawFromPassageTailV1 P X M hM hPass U q).resolve_right (fun h => h hTail)
    let E (y : ℝ) := ENNReal.ofReal (Real.exp (ν*y))
    have hEm : Measurable E := ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.measurable.comp (measurable_id.const_mul _))
    let V := P.map M
    have hC : (∫⁻ y, E y ∂V) = ⊤ := by
      rw [show V = P.map M from rfl,lintegral_map hEm hM]
      exact hCrit
    have hRest : (∫⁻ y in (Ioi (0:ℝ))ᶜ, E y ∂V) ≠ ⊤ := by
      have hLe : (∫⁻ y in (Ioi (0:ℝ))ᶜ, E y ∂V) ≤ V ((Ioi (0:ℝ))ᶜ) := by
        rw [← Measure.restrict_apply_univ,← lintegral_one]
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem ((measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))).compl)] with y hy
        have hy' : y ≤ 0 := by simpa only [mem_compl_iff,mem_Ioi,not_lt] using hy
        exact (ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hν.le hy'))).trans_eq ENNReal.ofReal_one
      exact ne_top_of_le_ne_top (measure_ne_top V _) hLe
    change (∫⁻ y, E y ∂U) = ⊤
    by_contra hn
    have hLV : (∫⁻ y in Ioi (0:ℝ), E y ∂V) ≠ ⊤ := by
      rw [show V = P.map M from rfl,hE]
      have hh : (∫⁻ y, E y ∂(c • U)) ≠ ⊤ := by
        rw [lintegral_smul_measure,smul_eq_mul]
        exact ENNReal.mul_ne_top hcf hn
      exact ne_top_of_le_ne_top hh (setLIntegral_le_lintegral _ _)
    exact (ENNReal.add_ne_top.mpr ⟨hLV,hRest⟩)
      ((lintegral_add_compl E measurableSet_Ioi).trans hC)
