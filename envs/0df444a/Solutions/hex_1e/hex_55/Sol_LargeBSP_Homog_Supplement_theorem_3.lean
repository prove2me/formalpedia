-- Prove2me | solution 1 for LargeBSP.Homog.Supplement.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:21.482631+00:00
-- url     : https://prove2.me/submissions/2d7f96cd-28a2-4a34-b93b-f2e72189b583

import Mathlib
import Definitions.hex_1d.hex_91.Def_LargeBSP_Homog_Supplement_Costs

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

open LargeBSP
open LargeBSP.Homog
open LargeBSP.Homog.Supplement
set_option maxHeartbeats 0

/-- Theorem 3, all curve and optimizer clauses; the ratio is interpreted only at positive
limiting surplus. The continuity point in the printed theorem is the mean cost, not a free c. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (ν κ : Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
    (c : ℕ → ℝ)
    (hXm : ∀ i, Measurable (X i)) (hXi : iIndepFun X P)
    (hXlaw : ∀ i, Measure.map (X i) P = ν)
    (hν0 : ν (Set.Iio 0) = 0) (hν1 : Integrable id ν)
    (hκ0 : κ (Set.Iio 0) = 0) (hκ1 : Integrable id κ) (hc : CostRegime c κ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      TendstoInMeasure P (fun N ω => Vbar (fun i => X i ω) N t) atTop
        (fun _ => Vlim ν t) ∧
      TendstoInMeasure P (fun N ω => cbar c (fun i => X i ω) N t) atTop
        (fun _ => t * meanCost κ)) ∧
    MaxFraction (fun t => Vlim ν t - t * meanCost κ) (tstar ν (meanCost κ)) ∧
    (ContinuousAt (cdf ν) (meanCost κ) →
      tstar ν (meanCost κ) = 1 - cdf ν (meanCost κ)) ∧
    ((0 < ∫ x, max (x - meanCost κ) 0 ∂ν) →
      Tendsto (fun N : ℕ => optProfit P X c N /
        ((N : ℝ) * ∫ x, max (x - meanCost κ) 0 ∂ν)) atTop (𝓝 1)) := by
          set m := meanCost κ with hm_def
          set F := cdf ν with hF_def
          have hm0 : 0 ≤ m := by
            have : 0 ≤ᵐ[κ] (id : ℝ → ℝ) := by
              rw [Filter.EventuallyLE, ae_iff]
              simpa [Set.Iio, not_le] using hκ0
            simpa [hm_def, meanCost] using integral_nonneg_of_ae this
          have hFneg : ∀ y < 0, F y = 0 := by
            intro y hy
            rw [hF_def, cdf_eq_real]
            have : ν (Set.Iic y) = 0 := measure_mono_null (Set.Iic_subset_Iio.mpr hy) hν0
            simp [Measure.real, this]
          have hFle : ∀ y, F y ≤ 1 := fun y => cdf_le_one ν y
          -- A_u nonempty for u < 1
          have hne : ∀ u < 1, ({y : ℝ | 0 ≤ y ∧ u ≤ F y}).Nonempty := by
            intro u hu
            have h := (tendsto_cdf_atTop ν).eventually (lt_mem_nhds hu)
            obtain ⟨y, hy⟩ := (h.and (eventually_ge_atTop 0)).exists
            exact ⟨y, hy.2, hy.1.le⟩
          have hbdd : ∀ u, BddBelow ({y : ℝ | 0 ≤ y ∧ u ≤ F y}) := fun u => ⟨0, fun y hy => hy.1⟩
          -- the set S defining tstar
          have hS_sub : ∀ s ∈ {s : ℝ | s ∈ Set.Ioo 0 1 ∧ m ≤ LargeBSP.Homog.quantile F (1 - s)},
              s ∈ Set.Ioo (0:ℝ) 1 := fun s hs => hs.1
          have htstar01 : tstar ν m ∈ Set.Icc (0:ℝ) 1 := by
            constructor
            · exact Real.sSup_nonneg (fun s hs => hs.1.1.le)
            · exact Real.sSup_le (fun s hs => hs.1.2.le) zero_le_one
          have h3 : ContinuousAt F m → tstar ν m = 1 - F m := by
            intro hcont
            -- elements below 1 - F m are in S
            have hin : ∀ s ∈ Set.Ioo 0 (1 - F m), s ∈ {s : ℝ | s ∈ Set.Ioo 0 1 ∧
                m ≤ LargeBSP.Homog.quantile F (1 - s)} := by
              intro s hs
              have hs1 : s < 1 := by linarith [hs.2, (cdf_nonneg ν m : 0 ≤ F m)]
              refine ⟨⟨hs.1, hs1⟩, ?_⟩
              apply le_csInf (hne _ (by linarith [hs.1]))
              intro y hy
              by_contra hlt
              push_neg at hlt
              have : F y ≤ F m := (cdf ν).mono hlt.le
              linarith [hy.2, hs.2]
            have hup : ∀ s ∈ {s : ℝ | s ∈ Set.Ioo 0 1 ∧
                m ≤ LargeBSP.Homog.quantile F (1 - s)}, s ≤ 1 - F m := by
              intro s hs
              by_contra hlt
              push_neg at hlt
              have hu : 1 - s < F m := by linarith
              have hu0 : 0 < 1 - s := by linarith [hs.1.2]
              have hev : ∀ᶠ y in 𝓝[<] m, 1 - s < F y :=
                (hcont.tendsto.eventually (lt_mem_nhds hu)).filter_mono nhdsWithin_le_nhds
              obtain ⟨y, hy1, hy2⟩ := (hev.and self_mem_nhdsWithin).exists
              rcases lt_or_ge y 0 with hy0 | hy0
              · rw [hFneg y hy0] at hy1; linarith
              · have : LargeBSP.Homog.quantile F (1 - s) ≤ y := csInf_le (hbdd _) ⟨hy0, hy1.le⟩
                have := hs.2
                have : y < m := hy2
                linarith
            rcases (sub_nonneg.mpr (hFle m)).eq_or_lt with h0 | hpos
            · rw [← h0]
              have : {s : ℝ | s ∈ Set.Ioo 0 1 ∧ m ≤ LargeBSP.Homog.quantile F (1 - s)} = ∅ := by
                ext s; simp only [Set.mem_empty_iff_false, iff_false]
                intro hs; have := hup s hs; have := hs.1.1; linarith
              show sSup _ = 0
              rw [this, Real.sSup_empty]
            · show sSup _ = 1 - F m
              apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
              · exact ⟨(1 - F m) / 2, hin _ ⟨by linarith, by linarith⟩⟩
              · exact hup
              · intro w hw
                refine ⟨max (w + (1 - F m - w) / 2) ((1 - F m) / 2), hin _ ⟨?_, ?_⟩, ?_⟩
                · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
                · exact max_lt (by linarith) (by linarith)
                · exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
          set Q := LargeBSP.Homog.quantile F with hQ_def
          have hQnn : ∀ u, 0 ≤ Q u := fun u => Real.sInf_nonneg (fun y hy => hy.1)
          have hQmono : MonotoneOn Q (Set.Ioo 0 1) := by
            intro u hu u' hu' huu'
            exact csInf_le_csInf (hbdd u) (hne u' hu'.2) (fun y hy => ⟨hy.1, le_trans huu' hy.2⟩)
          -- Q u ≤ y ↔ u ≤ F y on (0,1), y ≥ 0
          have hQiff : ∀ u ∈ Set.Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → (Q u ≤ y ↔ u ≤ F y) := by
            intro u hu y hy
            constructor
            · intro hQy
              have hlim : Tendsto (fun z => F z) (𝓝[>] y) (𝓝 (F y)) :=
                ((cdf ν).right_continuous y).mono Set.Ioi_subset_Ici_self
              apply ge_of_tendsto hlim
              filter_upwards [self_mem_nhdsWithin] with z hz
              have hlt : Q u < z := lt_of_le_of_lt hQy hz
              obtain ⟨a, ha, haz⟩ := exists_lt_of_csInf_lt (hne u hu.2) hlt
              exact le_trans ha.2 ((cdf ν).mono haz.le)
            · intro h
              exact csInf_le (hbdd u) ⟨hy, h⟩
          have hμmap : Measure.map Q (volume.restrict (Set.Ioo (0:ℝ) 1)) = ν := by
            have hae : AEMeasurable Q (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
              aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hQmono
            haveI : IsFiniteMeasure (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
              constructor; simp
            refine Measure.ext_of_Iic _ _ (fun y => ?_)
            rw [Measure.map_apply_of_aemeasurable hae measurableSet_Iic, Measure.restrict_apply' measurableSet_Ioo]
            rcases lt_or_ge y 0 with hy | hy
            · have : Q ⁻¹' Set.Iic y ∩ Set.Ioo 0 1 = ∅ := by
                ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false,
                  iff_false, not_and]
                intro h; linarith [hQnn u]
              rw [this, measure_empty, ← ofReal_cdf, ← hF_def, hFneg y hy, ENNReal.ofReal_zero]
            · rw [← ofReal_cdf, ← hF_def]
              have hS : Q ⁻¹' Set.Iic y ∩ Set.Ioo 0 1 = Set.Ioo 0 1 ∩ Set.Iic (F y) := by
                ext u
                simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic]
                constructor
                · rintro ⟨h1, h2⟩; exact ⟨h2, (hQiff u h2 y hy).1 h1⟩
                · rintro ⟨h2, h1⟩; exact ⟨(hQiff u h2 y hy).2 h1, h2⟩
              rw [hS]
              have hF0 : 0 ≤ F y := cdf_nonneg ν y
              apply le_antisymm
              · calc volume (Set.Ioo 0 1 ∩ Set.Iic (F y)) ≤ volume (Set.Ioc 0 (F y)) :=
                      measure_mono (fun u hu => ⟨hu.1.1, hu.2⟩)
                  _ = ENNReal.ofReal (F y) := by simp
              · calc ENNReal.ofReal (F y) = volume (Set.Ioo 0 (F y)) := by simp
                  _ ≤ volume (Set.Ioo 0 1 ∩ Set.Iic (F y)) :=
                      measure_mono (fun u hu => ⟨⟨hu.1, lt_of_lt_of_le hu.2 (hFle y)⟩, hu.2.le⟩)
          have hQint : Integrable Q (volume.restrict (Set.Ioo (0:ℝ) 1)) := by
            have hae : AEMeasurable Q (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
              aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hQmono
            have h1 : Integrable id (Measure.map Q (volume.restrict (Set.Ioo (0:ℝ) 1))) := by
              rw [hμmap]; exact hν1
            exact (integrable_map_measure aestronglyMeasurable_id hae).1 h1
          have hQii : IntervalIntegrable Q volume 0 1 := by
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
            exact (integrableOn_Ioc_iff_integrableOn_Ioo).2 hQint
          set q : ℝ → ℝ := fun s => Q (1 - s) with hq_def
          have hqii : IntervalIntegrable q volume 0 1 := by
            have := hQii.comp_sub_left 1
            simpa [q] using this.symm
          have hqii' : ∀ a b, a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 → IntervalIntegrable q volume a b :=
            fun a b ha hb => hqii.mono_set (by
              rw [Set.uIcc_of_le zero_le_one]
              exact Set.uIcc_subset_Icc ha hb)
          -- sign structure of q - m around tstar
          have hT := htstar01
          set T := tstar ν m with hT_def
          have hbelow : ∀ s ∈ Set.Ioo 0 T, m ≤ q s := by
            intro s hs
            have hSne : ({s : ℝ | s ∈ Set.Ioo 0 1 ∧ m ≤ Q (1 - s)}).Nonempty := by
              by_contra hE
              rw [Set.not_nonempty_iff_eq_empty] at hE
              have : T = 0 := by
                show sSup _ = 0
                rw [hE, Real.sSup_empty]
              linarith [hs.1, hs.2]
            obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hSne hs.2
            have h1 : s < 1 := by linarith [hs'.1.2]
            have : Q (1 - s') ≤ Q (1 - s) :=
              hQmono ⟨by linarith [hs'.1.2], by linarith [hs'.1.1]⟩ ⟨by linarith, by linarith [hs.1]⟩
                (by linarith)
            exact le_trans hs'.2 this
          have habove : ∀ s ∈ Set.Ioo T 1, q s ≤ m := by
            intro s hs
            by_contra hlt
            push_neg at hlt
            have hmem : s ∈ {s : ℝ | s ∈ Set.Ioo 0 1 ∧ m ≤ Q (1 - s)} :=
              ⟨⟨by linarith [hT.1, hs.1], hs.2⟩, hlt.le⟩
            have : s ≤ T := le_csSup ⟨1, fun x hx => hx.1.2.le⟩ hmem
            linarith [hs.1]
          have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, Vlim ν s - s * m ≤ Vlim ν T - T * m := by
            intro s hs
            have hV : ∀ t ∈ Set.Icc (0:ℝ) 1, Vlim ν t - t * m = ∫ x in (0:ℝ)..t, (q x - m) := by
              intro t ht
              rw [intervalIntegral.integral_sub (hqii' 0 t ⟨le_rfl, zero_le_one⟩ ht) intervalIntegrable_const]
              simp [Vlim, q, hQ_def, hF_def]
            rw [hV s hs, hV T hT]
            have hIs := (hqii' 0 s ⟨le_rfl, zero_le_one⟩ hs).sub (intervalIntegrable_const (c := m))
            have hIT := (hqii' 0 T ⟨le_rfl, zero_le_one⟩ hT).sub (intervalIntegrable_const (c := m))
            have hdiff := intervalIntegral.integral_interval_sub_left hIT hIs
            have hIsT := (hqii' s T hs hT).sub (intervalIntegrable_const (c := m))
            suffices 0 ≤ ∫ x in s..T, (q x - m) by linarith
            rcases le_or_gt s T with hsT | hsT
            · have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hsT
                (intervalIntegrable_const (c := (0:ℝ))) hIsT
                (fun x hx => sub_nonneg.mpr (hbelow x ⟨lt_of_le_of_lt hs.1 hx.1, hx.2⟩))
              simpa using this
            · rw [intervalIntegral.integral_symm, neg_nonneg]
              have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) hsT.le hIsT.symm
                (intervalIntegrable_const (c := (0:ℝ)))
                (fun x hx => sub_nonpos.mpr (habove x ⟨hx.1, lt_of_lt_of_le hx.2 hs.2⟩))
              simpa using this
          -- deterministic facts about the top set
          have hrank_lt : ∀ (x : ℕ → ℝ) (N a b : ℕ), (x b < x a ∨ (x a = x b ∧ a < b)) →
              rank x N a < rank x N b ∨ (a ∉ Finset.range N) := by
            intro x N a b hab
            by_cases ha : a ∈ Finset.range N
            · left
              unfold rank
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨a, ?_, ?_⟩
                · simp only [Finset.mem_filter]; exact ⟨ha, hab⟩
                · simp
              · intro j hj
                simp only [Finset.mem_filter] at hj ⊢
                refine ⟨hj.1, ?_⟩
                rcases hj.2 with h | h <;> rcases hab with h' | h'
                · left; linarith
                · left; linarith [h'.1]
                · left; linarith [h.1]
                · right; exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩
            · right; exact ha
          have hrank_inj : ∀ (x : ℕ → ℝ) (N : ℕ), Set.InjOn (rank x N) (Finset.range N) := by
            intro x N a ha b hb hab
            by_contra hne
            rcases lt_trichotomy (x a) (x b) with h | h | h
            · rcases hrank_lt x N b a (Or.inl h) with h1 | h1
              · omega
              · exact h1 hb
            · rcases lt_or_gt_of_ne hne with h2 | h2
              · rcases hrank_lt x N a b (Or.inr ⟨h, h2⟩) with h1 | h1
                · omega
                · exact h1 ha
              · rcases hrank_lt x N b a (Or.inr ⟨h.symm, h2⟩) with h1 | h1
                · omega
                · exact h1 hb
            · rcases hrank_lt x N a b (Or.inl h) with h1 | h1
              · omega
              · exact h1 ha
          have hrank_le : ∀ (x : ℕ → ℝ) (N i : ℕ), rank x N i < N ∨ i ∉ Finset.range N := by
            intro x N i
            by_cases hi : i ∈ Finset.range N
            · left
              unfold rank
              calc _ < (Finset.range N).card := by
                    apply Finset.card_lt_card
                    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
                    exact ⟨i, hi, by simp⟩
                _ = N := Finset.card_range N
            · right; exact hi
          have himage : ∀ (x : ℕ → ℝ) (N : ℕ), (Finset.range N).image (rank x N) = Finset.range N := by
            intro x N
            apply Finset.eq_of_subset_of_card_le
            · intro r hr
              obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
              rcases hrank_le x N i with h | h
              · exact Finset.mem_range.2 h
              · exact absurd hi h
            · rw [Finset.card_image_of_injOn (hrank_inj x N)]
          have hcard : ∀ (x : ℕ → ℝ) (N k : ℕ), k ≤ N → (topSet x N k).card = k := by
            intro x N k hk
            unfold topSet
            have : ((Finset.range N).filter (fun i => rank x N i < k)).image (rank x N) =
                Finset.range k := by
              ext r
              constructor
              · intro hr
                obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hr
                exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2
              · intro hr
                have hr' : r ∈ (Finset.range N).image (rank x N) := by
                  rw [himage]; simp at hr ⊢; omega
                obtain ⟨i, hi, hir⟩ := Finset.mem_image.1 hr'
                exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨hi, by rw [hir]; simpa using hr⟩, hir⟩
            rw [← Finset.card_image_of_injOn ((hrank_inj x N).mono (by
              intro i hi; exact (Finset.mem_filter.1 hi).1)), this, Finset.card_range]
          have hord : ∀ (x : ℕ → ℝ) (N k i j : ℕ), i ∈ topSet x N k → j ∈ Finset.range N →
              j ∉ topSet x N k → x j ≤ x i := by
            intro x N k i j hi hj hjn
            simp only [topSet, Finset.mem_filter, not_and, not_lt] at hi hjn
            by_contra h
            push Not at h
            rcases hrank_lt x N j i (Or.inl h) with h1 | h1
            · have := hjn hj; omega
            · exact h1 hj
          have hsub : ∀ (x : ℕ → ℝ) (N k : ℕ), topSet x N k ⊆ Finset.range N :=
            fun x N k => Finset.filter_subset _ _
          have hVle : ∀ (x : ℕ → ℝ) (N k : ℕ) (y : ℝ), k ≤ N →
              V x N k ≤ k * y + ∑ i ∈ Finset.range N, max (x i - y) 0 := by
            intro x N k y hk
            unfold V
            calc ∑ i ∈ topSet x N k, x i ≤ ∑ i ∈ topSet x N k, (y + max (x i - y) 0) :=
                  Finset.sum_le_sum (fun i _ => by linarith [le_max_left (x i - y) 0])
              _ = k * y + ∑ i ∈ topSet x N k, max (x i - y) 0 := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, hcard x N k hk, nsmul_eq_mul]
              _ ≤ k * y + ∑ i ∈ Finset.range N, max (x i - y) 0 := by
                  have := Finset.sum_le_sum_of_subset_of_nonneg (hsub x N k)
                    (fun i _ _ => le_max_right (x i - y) 0)
                  linarith
          have hVeq : ∀ (x : ℕ → ℝ) (N k : ℕ), 1 ≤ k → k ≤ N →
              ∃ y, V x N k = k * y + ∑ i ∈ Finset.range N, max (x i - y) 0 := by
            intro x N k hk1 hk
            have hne : (topSet x N k).Nonempty := by
              rw [← Finset.card_pos, hcard x N k hk]; omega
            obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image (topSet x N k) x hne
            refine ⟨x i0, ?_⟩
            rw [← Finset.sum_subset (hsub x N k) (fun j hj hjn => (max_eq_right (sub_nonpos.2
              (hord x N k i0 j hi0 hj hjn)) : max (x j - x i0) 0 = 0))]
            unfold V
            have : ∀ i ∈ topSet x N k, max (x i - x i0) 0 = x i - x i0 :=
              fun i hi => max_eq_left (by linarith [hmin i hi])
            rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const,
              hcard x N k hk, nsmul_eq_mul]
            ring
          have hV0 : ∀ (x : ℕ → ℝ) (N : ℕ), V x N 0 = 0 := by
            intro x N; simp [V, topSet]
          -- strong law for transforms of X
          have hslln : ∀ g : ℝ → ℝ, Measurable g → Integrable g ν →
              ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, g (X i ω)) atTop
                (𝓝 (∫ x, g x ∂ν)) := by
            intro g hg hgi
            have hint : Integrable (fun ω => g (X 0 ω)) P := by
              have : Integrable g (Measure.map (X 0) P) := by rw [hXlaw 0]; exact hgi
              exact this.comp_measurable (hXm 0)
            have hind : Pairwise (fun i j => IndepFun (fun ω => g (X i ω)) (fun ω => g (X j ω)) P) := by
              intro i j hij
              exact (hXi.comp (fun _ => g) (fun _ => hg)).indepFun hij
            have hid : ∀ i, IdentDistrib (fun ω => g (X i ω)) (fun ω => g (X 0 ω)) P P := by
              intro i
              have h0 : IdentDistrib (X i) (X 0) P P :=
                ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, by rw [hXlaw i, hXlaw 0]⟩
              exact h0.comp hg
            have := strong_law_ae (fun i ω => g (X i ω)) hint hind hid
            have hE : ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂ν := by
              rw [← hXlaw 0, integral_map (hXm 0).aemeasurable hg.aestronglyMeasurable]
            filter_upwards [this] with ω hω
            rw [← hE]
            simpa [smul_eq_mul] using hω
          -- limit-side duality: Vlim t = min_y (t y + E (X - y)^+)
          have hVlim_q : ∀ t, Vlim ν t = ∫ s in (0:ℝ)..t, q s := by
            intro t; simp [Vlim, q, hQ_def, hF_def]
          have hqpos : ∀ (y a b : ℝ), a ∈ Set.Icc (0:ℝ) 1 → b ∈ Set.Icc (0:ℝ) 1 →
              IntervalIntegrable (fun s => max (q s - y) 0) volume a b := by
            intro y a b ha hb
            have h := (hqii' a b ha hb).sub (intervalIntegrable_const (c := y))
            exact ⟨h.1.pos_part, h.2.pos_part⟩
          have hG : ∀ y, ∫ x, max (x - y) 0 ∂ν = ∫ s in (0:ℝ)..1, max (q s - y) 0 := by
            intro y
            have hae : AEMeasurable Q (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
              aemeasurable_restrict_of_monotoneOn measurableSet_Ioo hQmono
            rw [← hμmap, integral_map hae (by fun_prop : Continuous fun x : ℝ => max (x - y) 0).aestronglyMeasurable]
            have := intervalIntegral.integral_comp_sub_left (fun u => max (Q u - y) 0) (a := (0:ℝ)) (b := 1) 1
            simp only [sub_zero, sub_self] at this
            rw [show (fun s => max (q s - y) 0) = fun s => max (Q (1 - s) - y) 0 from rfl, this,
              intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          have hVlim_le : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ y, Vlim ν t ≤ t * y + ∫ x, max (x - y) 0 ∂ν := by
            intro t ht y
            rw [hVlim_q, hG]
            have h1 : ∫ s in (0:ℝ)..t, q s ≤ ∫ s in (0:ℝ)..t, (y + max (q s - y) 0) :=
              intervalIntegral.integral_mono_on ht.1 (hqii' 0 t ⟨le_rfl, zero_le_one⟩ ht)
                (intervalIntegrable_const.add (hqpos y 0 t ⟨le_rfl, zero_le_one⟩ ht))
                (fun s _ => by linarith [le_max_left (q s - y) 0])
            have h2' : ∫ s in (0:ℝ)..t, (y + max (q s - y) 0) = t * y + ∫ s in (0:ℝ)..t, max (q s - y) 0 := by
              rw [intervalIntegral.integral_add intervalIntegrable_const (hqpos y 0 t ⟨le_rfl, zero_le_one⟩ ht)]
              simp
            have h3' : ∫ s in (0:ℝ)..t, max (q s - y) 0 ≤ ∫ s in (0:ℝ)..1, max (q s - y) 0 :=
              intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
                (Filter.Eventually.of_forall (fun s => le_max_right _ _))
                (hqpos y 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩)
            linarith
          have hVlim_eq : ∀ t ∈ Set.Ioo (0:ℝ) 1, Vlim ν t = t * q t + ∫ x, max (x - q t) 0 ∂ν := by
            intro t ht
            set y := q t with hy
            have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
            rw [hVlim_q, hG]
            rw [← intervalIntegral.integral_add_adjacent_intervals (hqpos y 0 t ⟨le_rfl, zero_le_one⟩ ht')
              (hqpos y t 1 ht' ⟨zero_le_one, le_rfl⟩)]
            have hA : ∫ s in (0:ℝ)..t, max (q s - y) 0 = ∫ s in (0:ℝ)..t, (q s - y) := by
              apply intervalIntegral.integral_congr_ae
              refine Filter.Eventually.of_forall (fun s hs => ?_)
              rw [Set.uIoc_of_le ht.1.le] at hs
              apply max_eq_left
              rw [sub_nonneg]
              show Q (1 - t) ≤ Q (1 - s)
              rcases eq_or_lt_of_le hs.2 with h | h
              · rw [h]
              · exact hQmono ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [ht.2], by linarith [hs.1]⟩
                  (by linarith)
            have hB : ∫ s in t..(1:ℝ), max (q s - y) 0 = ∫ s in t..(1:ℝ), (0:ℝ) := by
              apply intervalIntegral.integral_congr_ae
              refine Filter.Eventually.of_forall (fun s hs => ?_)
              rw [Set.uIoc_of_le ht.2.le] at hs
              apply max_eq_right
              rw [sub_nonpos]
              show Q (1 - s) ≤ Q (1 - t)
              rcases eq_or_lt_of_le hs.2 with h | h
              · rw [h, sub_self]
                show sInf _ ≤ _
                rw [show {y : ℝ | 0 ≤ y ∧ (0:ℝ) ≤ F y} = Set.Ici 0 by
                  ext z; simp only [Set.mem_setOf_eq, Set.mem_Ici, and_iff_left_iff_imp]
                  intro _; exact cdf_nonneg ν z]
                rw [csInf_Ici]; exact hQnn _
              · exact hQmono ⟨by linarith [h], by linarith [hs.1, ht.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩
                  (by linarith [hs.1])
            rw [hA, hB, intervalIntegral.integral_sub (hqii' 0 t ⟨le_rfl, zero_le_one⟩ ht')
              intervalIntegrable_const]
            simp
          -- the almost-sure good event
          have hGint : ∀ y : ℝ, Integrable (fun x : ℝ => max (x - y) 0) ν := by
            intro y
            have := (hν1.sub (integrable_const y)).pos_part
            simpa using this
          have hgood : ∀ᵐ ω ∂P, (∀ i, 0 ≤ X i ω) ∧ ∀ r : ℚ,
              Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (X i ω - r) 0) atTop
                (𝓝 (∫ x, max (x - (r:ℝ)) 0 ∂ν)) := by
            have hpos : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := by
              rw [ae_all_iff]
              intro i
              have h1 : P (X i ⁻¹' Set.Iio 0) = 0 := by
                rw [← Measure.map_apply (hXm i) measurableSet_Iio, hXlaw i]; exact hν0
              rw [ae_iff]
              simpa [Set.preimage, not_le] using h1
            have hlaw : ∀ᵐ ω ∂P, ∀ r : ℚ,
                Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (X i ω - r) 0) atTop
                  (𝓝 (∫ x, max (x - (r:ℝ)) 0 ∂ν)) := by
              rw [ae_all_iff]
              intro r
              exact hslln (fun x => max (x - (r:ℝ)) 0) (by fun_prop) (hGint r)
            filter_upwards [hpos, hlaw] with ω h1 h2
            exact ⟨h1, h2⟩
          have hGlip : ∀ y y' : ℝ, |∫ x, max (x - y) 0 ∂ν - ∫ x, max (x - y') 0 ∂ν| ≤ |y - y'| := by
            intro y y'
            rw [← integral_sub (hGint y) (hGint y')]
            calc |∫ x, (max (x - y) 0 - max (x - y') 0) ∂ν| ≤ ∫ x, |max (x - y) 0 - max (x - y') 0| ∂ν :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ x, |y - y'| ∂ν := by
                  apply integral_mono ((hGint y).sub (hGint y')).abs (integrable_const _)
                  intro x
                  have := abs_max_sub_max_le_abs (x - y) (x - y') 0
                  simpa [abs_sub_comm, sub_sub_sub_cancel_left] using this
              _ = |y - y'| := by simp
          -- empirical tail integrals are 1-Lipschitz in the threshold
          have hglip : ∀ (x : ℕ → ℝ) (n : ℕ) (y y' : ℝ),
              |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i - y) 0 -
                (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i - y') 0| ≤ |y - y'| := by
            intro x n y y'
            rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
            rcases Nat.eq_zero_or_pos n with hn | hn
            · subst hn; simp
            · have hn' : (0:ℝ) < n := by exact_mod_cast hn
              rw [inv_mul_le_iff₀ hn']
              calc |∑ i ∈ Finset.range n, (max (x i - y) 0 - max (x i - y') 0)|
                  ≤ ∑ i ∈ Finset.range n, |max (x i - y) 0 - max (x i - y') 0| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i ∈ Finset.range n, |y - y'| := by
                    apply Finset.sum_le_sum
                    intro i _
                    have := abs_max_sub_max_le_abs (x i - y) (x i - y') 0
                    simpa [abs_sub_comm, sub_sub_sub_cancel_left] using this
                _ = n * |y - y'| := by simp
          -- uniform lower bound on compacts along the good event
          have hunif : ∀ x : ℕ → ℝ, (∀ r : ℚ,
              Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i - r) 0) atTop
                (𝓝 (∫ z, max (z - (r:ℝ)) 0 ∂ν))) →
              ∀ Y δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ y ∈ Set.Icc 0 Y,
                |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i - y) 0 - ∫ z, max (z - y) 0 ∂ν| ≤ δ := by
            intro x hx Y δ hδ
            obtain ⟨e, he0, he⟩ := exists_rat_btwn (show (0:ℝ) < δ / 3 by linarith)
            have he0' : (0:ℝ) < e := by exact_mod_cast he0
            set K := ⌈Y / e⌉₊ with hK
            have hev : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range (K + 1),
                |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i - ((j * e : ℚ) : ℝ)) 0 -
                  ∫ z, max (z - ((j * e : ℚ) : ℝ)) 0 ∂ν| < δ / 3 := by
              rw [Filter.eventually_all_finset]
              intro j _
              have := (hx (j * e)).sub (tendsto_const_nhds (x := ∫ z, max (z - ((j * e : ℚ) : ℝ)) 0 ∂ν))
              rw [sub_self] at this
              have h2 := (this.abs).eventually (gt_mem_nhds (show |(0:ℝ)| < δ / 3 by simp; linarith))
              exact h2
            filter_upwards [hev] with n hn y hy
            set j := ⌊y / e⌋₊ with hj
            have hjK : j ∈ Finset.range (K + 1) := by
              rw [Finset.mem_range, Nat.lt_succ_iff]
              exact Nat.floor_le_ceil _ |>.trans' (Nat.floor_mono (div_le_div_of_nonneg_right hy.2 he0'.le))
            have hjy : |y - ((j * e : ℚ) : ℝ)| ≤ δ / 3 := by
              have h1 : (j : ℝ) ≤ y / e := Nat.floor_le (div_nonneg hy.1 he0'.le)
              have h2 : y / e < j + 1 := Nat.lt_floor_add_one _
              have h1' : (j : ℝ) * e ≤ y := by rwa [le_div_iff₀ he0'] at h1
              have h2' : y < (j + 1) * e := by rwa [div_lt_iff₀ he0'] at h2
              push_cast
              rw [abs_le]; constructor <;> nlinarith
            have hA := hglip x n y ((j * e : ℚ) : ℝ)
            have hB := hGlip y ((j * e : ℚ) : ℝ)
            have hC := hn j hjK
            rw [abs_le] at hA hB ⊢
            have hC' := abs_lt.1 hC
            constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hC'.1, hC'.2, hjy]
          -- Remaining plan (clause 1, Vbar): on the hgood event, Vbar N t = V(k)/N with k = ⌊N t⌋.
          -- Upper: hVle with a rational y near q t, plus hVlim_eq and hGlip.  Lower: hVeq gives y_N ≥ 0
          -- with equality; for y ≤ Y use hunif and hVlim_le; for y > Y use (k/N) Y ≥ Vlim t.
          -- Then tendstoInMeasure via a.e. convergence (needs measurability of ω ↦ Vbar).
          obtain ⟨mc, hmc⟩ : ∃ mc : ℝ → ℝ, ∀ s, mc s = s * m := ⟨_, fun _ => rfl⟩
          have hVcont : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ContinuousOn (Vlim ν) (Set.Icc 0 1) := by
            intro ν _
            have hne : ∀ l : ℝ, l < 1 → ({y : ℝ | 0 ≤ y ∧ l ≤ cdf ν y}).Nonempty := by
              intro l hl
              have := (tendsto_cdf_atTop (μ := ν)).eventually (eventually_ge_nhds hl)
              obtain ⟨y, hy⟩ := (this.and (eventually_ge_atTop 0)).exists
              exact ⟨y, hy.2, hy.1⟩
            have hmono : ∀ l l' : ℝ, l ≤ l' → l' < 1 → quantile (cdf ν) l ≤ quantile (cdf ν) l' := by
              intro l l' hll' hl'
              apply csInf_le_csInf ⟨0, fun y hy => hy.1⟩ (hne l' hl')
              intro y hy; exact ⟨hy.1, le_trans hll' hy.2⟩
            have hanti : ∀ t : ℝ, 0 < t → AntitoneOn (fun s => quantile (cdf ν) (1 - s)) (Set.uIcc t 1) := by
              intro t ht s hs s' hs' hss'
              have h1 : 0 < s := by
                rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1, h.2]
              have h2 : 0 < s' := by linarith
              exact hmono _ _ (by linarith) (by linarith)
            by_cases hI : IntervalIntegrable (fun s => quantile (cdf ν) (1 - s)) volume 0 1
            · have := intervalIntegral.continuousOn_primitive_interval' hI (a := 0) (by simp)
              rw [Set.uIcc_of_le zero_le_one] at this
              exact this
            · have hz : ∀ t ∈ Set.Icc (0:ℝ) 1, Vlim ν t = 0 := by
                intro t ht
                rcases eq_or_lt_of_le ht.1 with h | h
                · subst h; simp [Vlim]
                · unfold Vlim
                  apply intervalIntegral.integral_undef
                  intro h0
                  exact hI (h0.trans (hanti t h).intervalIntegrable)
              exact (continuousOn_const (c := (0:ℝ))).congr hz
          obtain ⟨M, hM0, hMa⟩ : ∃ M, 0 ≤ M ∧ ∀ᵐ a ∂κ, 0 ≤ a ∧ a ≤ M := by
            obtain ⟨⟨M, hM⟩, hconv⟩ := hc
            have hM0 : 0 ≤ M := (hM 0).1.trans (hM 0).2
            refine ⟨M, hM0, ?_⟩
            have h1 : cdf κ M = 1 := by
              have := hconv M hM0
              have heq : ∀ᶠ N in atTop, (1:ℝ) = empCdf c N M := by
                filter_upwards [eventually_ge_atTop 1] with N hN
                unfold empCdf
                rw [Finset.filter_true_of_mem (fun n _ => (hM n).2), Finset.card_range]
                have : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
                field_simp
              exact tendsto_nhds_unique (tendsto_const_nhds.congr' heq) this |>.symm
            have h2 : κ (Set.Iic M) = 1 := by
              rw [cdf_eq_real, measureReal_def] at h1
              exact (ENNReal.toReal_eq_one_iff _).1 h1
            have h3 : κ (Set.Ioi M) = 0 := by
              rw [← Set.compl_Iic]; exact (prob_compl_eq_zero_iff measurableSet_Iic).2 h2
            have hA : ∀ᵐ a ∂κ, 0 ≤ a := by rw [ae_iff]; simpa [not_le, Set.Iio] using hκ0
            have hB : ∀ᵐ a ∂κ, a ≤ M := by rw [ae_iff]; simpa [not_le, Set.Ioi] using h3
            filter_upwards [hA, hB] with a ha hb using ⟨ha, hb⟩
          have hwlln : ∀ (g : ℕ → ℝ → ℝ) (B : ℝ), (∀ i, Measurable (g i)) → (∀ i z, |g i z| ≤ B) →
              ∀ ε : ℝ, 0 < ε → Tendsto (fun N : ℕ => P {ω | ε ≤ |(∑ i ∈ Finset.range N, g i (X i ω)) / N -
                (∑ i ∈ Finset.range N, ∫ ω', g i (X i ω') ∂P) / N|}) atTop (𝓝 0) := by
            intro g B hg hB ε hε
            set Y : ℕ → Ω → ℝ := fun i ω => g i (X i ω) with hYdef
            have hYm : ∀ i, Measurable (Y i) := fun i => (hg i).comp (hXm i)
            have hYL : ∀ i, MemLp (Y i) 2 P := fun i =>
              memLp_of_bounded (a := -B) (b := B) (Filter.Eventually.of_forall (fun ω => abs_le.1 (hB i (X i ω))))
                (hYm i).aestronglyMeasurable 2
            have hYi : iIndepFun Y P := hXi.comp (fun i => g i) hg
            have hvar : ∀ i, variance (Y i) P ≤ B ^ 2 := by
              intro i
              have := variance_le_sq_of_bounded (μ := P) (a := -B) (b := B)
                (Filter.Eventually.of_forall (fun ω => abs_le.1 (hB i (X i ω)))) (hYm i).aemeasurable
              calc variance (Y i) P ≤ ((B - -B) / 2) ^ 2 := this
                _ = B ^ 2 := by ring
            have key : ∀ N : ℕ, 1 ≤ N → P {ω | ε ≤ |(∑ i ∈ Finset.range N, g i (X i ω)) / N -
                (∑ i ∈ Finset.range N, ∫ ω', g i (X i ω') ∂P) / N|} ≤ ENNReal.ofReal (B ^ 2 / (N * ε ^ 2)) := by
              intro N hN
              have hNpos : (0:ℝ) < N := by exact_mod_cast hN
              set S : Ω → ℝ := ∑ i ∈ Finset.range N, Y i with hS
              have hSL : MemLp S 2 P := memLp_finsetSum' _ (fun i _ => hYL i)
              have hES : P[S] = ∑ i ∈ Finset.range N, ∫ ω', g i (X i ω') ∂P := by
                rw [hS]; simp only [Finset.sum_apply]
                rw [integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
              have hVS : variance S P ≤ N * B ^ 2 := by
                rw [hS, IndepFun.variance_sum (fun i _ => hYL i)
                  (fun i _ j _ hij => hYi.indepFun hij)]
                calc ∑ i ∈ Finset.range N, variance (Y i) P ≤ ∑ i ∈ Finset.range N, B ^ 2 :=
                      Finset.sum_le_sum (fun i _ => hvar i)
                  _ = N * B ^ 2 := by simp
              have hset : {ω | ε ≤ |(∑ i ∈ Finset.range N, g i (X i ω)) / N -
                  (∑ i ∈ Finset.range N, ∫ ω', g i (X i ω') ∂P) / N|} = {ω | N * ε ≤ |S ω - P[S]|} := by
                ext ω
                simp only [Set.mem_ofPred_eq, hES, hS, Finset.sum_apply, hYdef]
                rw [← sub_div, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos, mul_comm]
                rw [integral_finsetSum _ (fun i _ => (hYL i).integrable one_le_two)]
              rw [hset]
              refine (meas_ge_le_variance_div_sq hSL (mul_pos hNpos hε)).trans ?_
              apply ENNReal.ofReal_le_ofReal
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have := sq_nonneg B
              calc variance S P * (N * ε ^ 2) ≤ (N * B ^ 2) * (N * ε ^ 2) :=
                    mul_le_mul_of_nonneg_right hVS (by positivity)
                _ = B ^ 2 * (N * ε) ^ 2 := by ring
            have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (B ^ 2 / (N * ε ^ 2))) atTop (𝓝 0) := by
              rw [← ENNReal.ofReal_zero]
              apply ENNReal.tendsto_ofReal
              have : Tendsto (fun N : ℕ => (B ^ 2 / ε ^ 2) * (N : ℝ)⁻¹) atTop (𝓝 ((B ^ 2 / ε ^ 2) * 0)) :=
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul _
              rw [mul_zero] at this
              refine this.congr (fun N => ?_)
              field_simp
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
              (Filter.Eventually.of_forall (fun N => zero_le)) ?_
            filter_upwards [eventually_ge_atTop 1] with N hN using key N hN
          obtain ⟨Mc, hcMc⟩ := hc.1
          have hcnn : ∀ n, 0 ≤ c n ∧ c n ≤ max M Mc := fun n =>
            ⟨(hcMc n).1, le_trans (hcMc n).2 (le_max_right _ _)⟩
          have hMa' : ∀ᵐ a ∂κ, 0 ≤ a ∧ a ≤ max M Mc := by
            filter_upwards [hMa] with a ha using ⟨ha.1, le_trans ha.2 (le_max_left _ _)⟩
          have hdet : ∀ G : ℝ → ℝ, Continuous G → Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, G (c i)) / N) atTop
              (𝓝 (∫ a, G a ∂κ)) := by
            intro G hG
            set L := max M Mc + 1 with hL
            have hLpos : 0 < L := by have := le_max_left M Mc; linarith
            obtain ⟨B, hB⟩ : ∃ B, ∀ a ∈ Set.Icc 0 L, ‖G a‖ ≤ B :=
              isCompact_Icc.exists_bound_of_continuousOn hG.continuousOn
            have hGint : Integrable G κ := by
              refine Integrable.mono' (integrable_const B) hG.aestronglyMeasurable ?_
              filter_upwards [hMa'] with a ha using hB a ⟨ha.1, by linarith [ha.2]⟩
            have hUC := isCompact_Icc.uniformContinuousOn_of_continuous (hG.continuousOn (s := Set.Icc 0 L))
            rw [Metric.uniformContinuousOn_iff] at hUC
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨η, hη, hηG⟩ := hUC (ε / 4) (by linarith)
            obtain ⟨K, hK⟩ := exists_nat_gt (L / η)
            have hKpos : (0:ℝ) < K := lt_trans (div_pos hLpos hη) hK
            have hLK : L / K < η := by
              rw [div_lt_iff₀ hKpos]; rw [div_lt_iff₀ hη] at hK; linarith
            set y : ℕ → ℝ := fun k => k * L / K with hy
            have hy0 : ∀ k, 0 ≤ y k := fun k => by simp only [hy]; positivity
            have hyK : y K = L := by simp only [hy]; field_simp
            set s : ℝ → ℝ := fun a => G L - ∑ k ∈ Finset.range K,
              (G (y (k+1)) - G (y k)) * (if a ≤ y k then (1:ℝ) else 0) with hs
            have hs_close : ∀ a ∈ Set.Icc 0 L, |G a - s a| < ε / 4 := by
              intro a ha
              set j := ⌈a * K / L⌉₊ with hj
              have hjle : ∀ k : ℕ, (a ≤ y k ↔ j ≤ k) := by
                intro k
                rw [hj, Nat.ceil_le]
                simp only [hy]
                rw [div_le_iff₀ hLpos, le_div_iff₀ hKpos]
              have hjK : j ≤ K := (hjle K).1 (by rw [hyK]; exact ha.2)
              have hsum : ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * (if a ≤ y k then (1:ℝ) else 0)
                  = G (y K) - G (y j) := by
                have h1 : ∀ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * (if a ≤ y k then (1:ℝ) else 0)
                    = if j ≤ k then G (y (k+1)) - G (y k) else 0 := by
                  intro k _
                  by_cases h : j ≤ k
                  · rw [if_pos ((hjle k).2 h), if_pos h, mul_one]
                  · rw [if_neg (fun h' => h ((hjle k).1 h')), if_neg h, mul_zero]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
                have h2 : (Finset.range K).filter (fun k => j ≤ k) = Finset.Ico j K := by
                  ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
                rw [h2, Finset.sum_Ico_eq_sum_range]
                have h3 := Finset.sum_range_sub (fun k => G (y (j + k))) (K - j)
                simp only [Nat.add_sub_cancel' hjK, add_zero] at h3
                rw [← h3]
                apply Finset.sum_congr rfl
                intro k _
                rfl
              have hsa : s a = G (y j) := by
                simp only [hs]; rw [hsum, hyK]; ring
              rw [hsa]
              have hyj0 : 0 ≤ y j := hy0 j
              have hyjL : y j ≤ L := by
                rw [← hyK]; simp only [hy]
                apply div_le_div_of_nonneg_right _ hKpos.le
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjK) hLpos.le
              have hayj : a ≤ y j := (hjle j).2 le_rfl
              have hyja : y j < a + L / K := by
                have hlt : (j:ℝ) < a * K / L + 1 := Nat.ceil_lt_add_one (by have := ha.1; positivity)
                simp only [hy]
                rw [div_lt_iff₀ hKpos]
                have : (a * K / L + 1) * L = a * K + L := by field_simp
                calc (j:ℝ) * L < (a * K / L + 1) * L := mul_lt_mul_of_pos_right hlt hLpos
                  _ = (a + L / K) * K := by rw [this]; field_simp
              have hd : dist a (y j) < η := by
                rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
              have := hηG a ha (y j) ⟨hyj0, hyjL⟩ hd
              rwa [Real.dist_eq] at this
            have hind : ∀ z : ℝ, Integrable (fun a : ℝ => if a ≤ z then (1:ℝ) else 0) κ := by
              intro z
              refine (integrable_const (1:ℝ)).mono'
                (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable
                (ae_of_all _ (fun a => ?_))
              split_ifs <;> simp
            have hindI : ∀ z : ℝ, ∫ a, (if a ≤ z then (1:ℝ) else 0) ∂κ = cdf κ z := by
              intro z
              have : (fun a : ℝ => if a ≤ z then (1:ℝ) else 0) = (Set.Iic z).indicator 1 := by
                funext a; simp [Set.indicator, Set.mem_Iic]
              rw [this, integral_indicator_one measurableSet_Iic, cdf_eq_real]
            have hsint : Integrable s κ :=
              (integrable_const _).sub (integrable_finset_sum _ (fun k _ => (hind (y k)).const_mul _))
            have hsI : ∫ a, s a ∂κ = G L - ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * cdf κ (y k) := by
              simp only [hs]
              rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun k _ => (hind (y k)).const_mul _)),
                integral_finset_sum _ (fun k _ => (hind (y k)).const_mul _)]
              simp only [integral_const_mul, hindI, integral_const, smul_eq_mul, probReal_univ, one_mul]
            have hemp : ∀ N : ℕ, 1 ≤ N → (∑ i ∈ Finset.range N, s (c i)) / N =
                G L - ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * empCdf c N (y k) := by
              intro N hN
              have hNpos : (0:ℝ) < N := by exact_mod_cast hN
              simp only [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, Finset.sum_boole]
              unfold empCdf
              rw [sub_div, Finset.sum_div]
              congr 1
              · field_simp
              · apply Finset.sum_congr rfl; intro k _; ring
            have hlim : Tendsto (fun N : ℕ => G L - ∑ k ∈ Finset.range K, (G (y (k+1)) - G (y k)) * empCdf c N (y k))
                atTop (𝓝 (∫ a, s a ∂κ)) := by
              rw [hsI]
              exact tendsto_const_nhds.sub (tendsto_finset_sum _ (fun k _ => (hc.2 _ (hy0 k)).const_mul _))
            obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hlim (ε / 4) (by linarith)
            refine ⟨max N0 1, fun N hN => ?_⟩
            have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            have e2 := hN0 N (le_trans (le_max_left _ _) hN)
            rw [← hemp N hN1] at e2
            have e1 : |(∑ i ∈ Finset.range N, G (c i)) / N - (∑ i ∈ Finset.range N, s (c i)) / N| ≤ ε / 4 := by
              rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
              refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
              calc ∑ i ∈ Finset.range N, |G (c i) - s (c i)| ≤ ∑ i ∈ Finset.range N, ε / 4 :=
                    Finset.sum_le_sum (fun i _ => (hs_close (c i) ⟨(hcnn i).1, by linarith [(hcnn i).2]⟩).le)
                _ = ε / 4 * N := by simp [mul_comm]
            have e3 : |∫ a, s a ∂κ - ∫ a, G a ∂κ| ≤ ε / 4 := by
              rw [← integral_sub hsint hGint]
              have := norm_integral_le_of_norm_le_const (μ := κ) (C := ε / 4) (f := fun a => s a - G a) (by
                filter_upwards [hMa'] with a ha
                rw [Real.norm_eq_abs, abs_sub_comm]
                exact (hs_close a ⟨ha.1, by linarith [ha.2]⟩).le)
              simpa [probReal_univ] using this
            rw [Real.dist_eq] at e2 ⊢
            calc |(∑ i ∈ Finset.range N, G (c i)) / N - ∫ a, G a ∂κ|
                ≤ |(∑ i ∈ Finset.range N, G (c i)) / N - (∑ i ∈ Finset.range N, s (c i)) / N| +
                  |(∑ i ∈ Finset.range N, s (c i)) / N - ∫ a, s a ∂κ| + |∫ a, s a ∂κ - ∫ a, G a ∂κ| := by
                  have := abs_sub_le ((∑ i ∈ Finset.range N, G (c i)) / N) ((∑ i ∈ Finset.range N, s (c i)) / N) (∫ a, s a ∂κ)
                  have := abs_sub_le ((∑ i ∈ Finset.range N, G (c i)) / N) (∫ a, s a ∂κ) (∫ a, G a ∂κ)
                  linarith
              _ < ε := by linarith
          have hmeasV : ∀ (w : ℕ → Ω → ℝ), (∀ i, Measurable (w i)) → ∀ N n : ℕ,
              Measurable (fun ω => ∑ i ∈ topSet (fun i => X i ω) N n, w i ω) := by
            intro w hw N n
            have hrank : ∀ i, Measurable (fun ω => rank (fun i => X i ω) N i) := by
              intro i
              have : (fun ω => rank (fun i => X i ω) N i) = fun ω => ∑ j ∈ Finset.range N,
                  if (X i ω < X j ω ∨ (X j ω = X i ω ∧ j < i)) then 1 else 0 := by
                funext ω; simp only [rank, Finset.card_filter]
              rw [this]
              refine Finset.measurable_sum _ (fun j _ => ?_)
              refine Measurable.ite ?_ measurable_const measurable_const
              refine MeasurableSet.union (measurableSet_lt (hXm i) (hXm j)) ?_
              refine MeasurableSet.inter (measurableSet_eq_fun (hXm j) (hXm i)) ?_
              exact MeasurableSet.const _
            have : (fun ω => ∑ i ∈ topSet (fun i => X i ω) N n, w i ω) = fun ω => ∑ i ∈ Finset.range N,
                if rank (fun i => X i ω) N i < n then w i ω else 0 := by
              funext ω; simp only [topSet, Finset.sum_filter]
            rw [this]
            refine Finset.measurable_sum _ (fun i _ => ?_)
            exact Measurable.ite (hrank i (measurableSet_Iio)) (hw i) measurable_const
          have hdown : ∀ (x : ℕ → ℝ) (N : ℕ) (S : Finset ℕ), S ⊆ Finset.range N →
              (∀ i ∈ S, ∀ j ∈ Finset.range N, (x i < x j ∨ (x j = x i ∧ j < i)) → j ∈ S) →
              topSet x N S.card = S := by
            intro x N S hSN hS
            have hsub' : S ⊆ topSet x N S.card := by
              intro i hi
              simp only [topSet, Finset.mem_filter]
              refine ⟨hSN hi, ?_⟩
              unfold rank
              apply Finset.card_lt_card
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨i, hi, ?_⟩
                simp only [Finset.mem_filter, not_and]
                intro _ h
                rcases h with h | h
                · exact lt_irrefl _ h
                · exact lt_irrefl _ h.2
              · intro j hj
                simp only [Finset.mem_filter] at hj
                exact hS i hi j hj.1 hj.2
            have hle : S.card ≤ N := by
              have := Finset.card_le_card hSN
              simpa using this
            exact (Finset.eq_of_subset_of_card_le hsub' (by rw [hcard x N S.card hle])).symm
          have hcostlip : ∀ (x : ℕ → ℝ) (N k k' : ℕ), k ≤ N → k' ≤ N →
              |cost c x N k - cost c x N k'| ≤ max M Mc * |(k:ℝ) - k'| := by
            have hmain : ∀ (x : ℕ → ℝ) (N k k' : ℕ), k ≤ k' → k' ≤ N →
                0 ≤ cost c x N k' - cost c x N k ∧
                cost c x N k' - cost c x N k ≤ max M Mc * ((k':ℝ) - k) := by
              intro x N k k' hkk hk'
              have hnest : topSet x N k ⊆ topSet x N k' := by
                intro i hi
                simp only [topSet, Finset.mem_filter] at hi ⊢
                exact ⟨hi.1, lt_of_lt_of_le hi.2 hkk⟩
              have hdiff : cost c x N k' - cost c x N k = ∑ i ∈ topSet x N k' \ topSet x N k, c i := by
                unfold cost
                rw [← Finset.sum_sdiff hnest]; ring
              have hcd : (topSet x N k' \ topSet x N k).card = k' - k := by
                rw [Finset.card_sdiff_of_subset hnest, hcard x N k' hk', hcard x N k (le_trans hkk hk')]
              rw [hdiff]
              constructor
              · exact Finset.sum_nonneg (fun i _ => (hcnn i).1)
              · calc ∑ i ∈ topSet x N k' \ topSet x N k, c i
                    ≤ ∑ i ∈ topSet x N k' \ topSet x N k, max M Mc :=
                      Finset.sum_le_sum (fun i _ => (hcnn i).2)
                  _ = ((k' - k : ℕ) : ℝ) * max M Mc := by
                      rw [Finset.sum_const, hcd, nsmul_eq_mul]
                  _ = max M Mc * ((k':ℝ) - k) := by
                      rw [Nat.cast_sub hkk]; ring
            intro x N k k' hk hk'
            rcases le_total k k' with h | h
            · obtain ⟨h1, h2⟩ := hmain x N k k' h hk'
              have hkr : (k:ℝ) ≤ k' := by exact_mod_cast h
              rw [abs_sub_comm, abs_of_nonneg h1, abs_sub_comm, abs_of_nonneg (by linarith)]
              exact h2
            · obtain ⟨h1, h2⟩ := hmain x N k' k h hk
              have hkr : (k':ℝ) ≤ k := by exact_mod_cast h
              rw [abs_of_nonneg h1, abs_of_nonneg (by linarith)]
              exact h2
          have hVbar : ∀ t ∈ Set.Icc (0:ℝ) 1,
              TendstoInMeasure P (fun N ω => Vbar (fun i => X i ω) N t) atTop
                (fun _ => Vlim ν t) := by
            intro t ht
            have hmVb : ∀ N : ℕ, AEStronglyMeasurable (fun ω => Vbar (fun i => X i ω) N t) P := by
              intro N
              have h := hmeasV X hXm N ⌊(N:ℝ) * t⌋₊
              exact (h.div_const (N:ℝ)).aestronglyMeasurable
            apply tendstoInMeasure_of_tendsto_ae hmVb
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · subst h0
              have hV : ∀ N ω, Vbar (fun i => X i ω) N 0 = 0 := by intro N ω; simp [Vbar, V, topSet]
              have h1 : Vlim ν 0 = 0 := by simp [Vlim]
              exact Filter.Eventually.of_forall (fun ω => by simp only [hV, h1]; exact tendsto_const_nhds)
            rcases eq_or_lt_of_le ht.2 with h1 | h1
            · subst h1
              have htop : ∀ (x : ℕ → ℝ) N, topSet x N N = Finset.range N := fun x N =>
                Finset.eq_of_subset_of_card_le (hsub x N N) (by rw [hcard x N N le_rfl, Finset.card_range])
              have hnn : ∀ᵐ x ∂ν, 0 ≤ x := by rw [ae_iff]; simpa [Set.Iio, not_le] using hν0
              have hVl : Vlim ν 1 = ∫ x, id x ∂ν := by
                rw [hVlim_q]
                have e1 : ∫ s in (0:ℝ)..1, q s = ∫ s in (0:ℝ)..1, max (q s - 0) 0 := by
                  apply intervalIntegral.integral_congr
                  intro s _
                  simp only [sub_zero]
                  exact (max_eq_left (hQnn (1 - s))).symm
                rw [e1, ← hG 0]
                apply integral_congr_ae
                filter_upwards [hnn] with x hx
                simp only [sub_zero, id]
                exact max_eq_left hx
              filter_upwards [hslln id measurable_id hν1] with ω hω
              rw [hVl]
              refine hω.congr' (Filter.Eventually.of_forall (fun N => ?_))
              simp only [Vbar, mul_one, Nat.floor_natCast, V, htop, id]
              rw [div_eq_inv_mul]
            have ht' : t ∈ Set.Ioo (0:ℝ) 1 := ⟨h0, h1⟩
            have ht'' : t ∈ Set.Icc (0:ℝ) 1 := ht
            have hVt := hVlim_eq t ht'
            have hinv : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
            have hkf : ∀ N : ℕ, ((⌊(N:ℝ) * t⌋₊ : ℝ) ≤ N * t ∧ (N:ℝ) * t - 1 < ⌊(N:ℝ) * t⌋₊ ∧
                ⌊(N:ℝ) * t⌋₊ ≤ N) := by
              intro N
              have hNt : 0 ≤ (N:ℝ) * t := mul_nonneg (Nat.cast_nonneg N) h0.le
              refine ⟨Nat.floor_le hNt, Nat.sub_one_lt_floor _, ?_⟩
              apply Nat.floor_le_of_le
              exact mul_le_of_le_one_right (Nat.cast_nonneg N) h1.le
            have hdetV : ∀ x : ℕ → ℝ, (∀ i, 0 ≤ x i) → (∀ r : ℚ,
                Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, max (x i - r) 0) atTop
                  (𝓝 (∫ z, max (z - (r:ℝ)) 0 ∂ν))) →
                Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * V x N ⌊(N:ℝ) * t⌋₊) atTop (𝓝 (Vlim ν t)) := by
              intro x hx hlaw
              rw [tendsto_order]
              constructor
              · intro a' ha'
                have hδ : 0 < Vlim ν t - a' := by linarith
                obtain ⟨δ, hδdef⟩ : ∃ δ, δ = Vlim ν t - a' := ⟨_, rfl⟩
                obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2 * (|Vlim ν t| + 1) / t := ⟨_, rfl⟩
                have hY0 : 0 ≤ Y := by rw [hY]; positivity
                have htY : t / 2 * Y = |Vlim ν t| + 1 := by rw [hY]; field_simp
                obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min (t / 2) (δ / (4 * (Y + 1))) := ⟨_, rfl⟩
                have hηpos : 0 < η := by rw [hη]; apply lt_min (by linarith); apply div_pos (by linarith); linarith
                have hηY : η * Y ≤ δ / 4 := by
                  have h1 : η ≤ δ / (4 * (Y + 1)) := by rw [hη]; exact min_le_right _ _
                  have h2 : η * Y ≤ δ / (4 * (Y + 1)) * Y := mul_le_mul_of_nonneg_right h1 hY0
                  have h3 : δ / (4 * (Y + 1)) * Y ≤ δ / 4 := by
                    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
                    nlinarith
                  linarith
                have hηt : η ≤ t / 2 := by rw [hη]; exact min_le_left _ _
                filter_upwards [hunif x hlaw Y (δ/2) (by linarith), (tendsto_order.1 hinv).2 η hηpos,
                  eventually_ge_atTop 1] with N hU hN hN1
                obtain ⟨hk1', hk2', hkN⟩ := hkf N
                set k := ⌊(N:ℝ) * t⌋₊ with hkdef
                have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
                have hNinv0 : 0 ≤ (N:ℝ)⁻¹ := inv_nonneg.2 hNpos.le
                have hr1 : (N:ℝ)⁻¹ * k ≤ t := by
                  rw [inv_mul_le_iff₀ hNpos]; linarith
                have hr2 : t - η < (N:ℝ)⁻¹ * k := by
                  have : (N:ℝ)⁻¹ * ((N:ℝ) * t - 1) = t - (N:ℝ)⁻¹ := by field_simp
                  have h2 : (N:ℝ)⁻¹ * ((N:ℝ) * t - 1) ≤ (N:ℝ)⁻¹ * k :=
                    mul_le_mul_of_nonneg_left hk2'.le hNinv0
                  linarith
                have hk1 : 1 ≤ k := by
                  have : (0:ℝ) < k := by
                    have : (N:ℝ)⁻¹ * k > 0 := by linarith
                    by_contra hc; push Not at hc
                    have : (N:ℝ)⁻¹ * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hNinv0 hc
                    linarith
                  exact_mod_cast this
                obtain ⟨y, hy⟩ := hVeq x N k hk1 hkN
                set y' := max y 0 with hy'def
                have hy'0 : 0 ≤ y' := le_max_right _ _
                have hVy : (k:ℝ) * y' + ∑ i ∈ Finset.range N, max (x i - y') 0 ≤ V x N k := by
                  rcases le_or_gt 0 y with hy0 | hy0
                  · rw [hy'def, max_eq_left hy0, hy]
                  · rw [hy'def, max_eq_right hy0.le, hy]
                    have e1 : ∑ i ∈ Finset.range N, max (x i - y) 0 = ∑ i ∈ Finset.range N, (x i - y) :=
                      Finset.sum_congr rfl (fun i _ => max_eq_left (by linarith [hx i]))
                    have e2 : ∑ i ∈ Finset.range N, max (x i - 0) 0 = ∑ i ∈ Finset.range N, x i :=
                      Finset.sum_congr rfl (fun i _ => by rw [sub_zero]; exact max_eq_left (hx i))
                    rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                    have : (k:ℝ) ≤ N := by exact_mod_cast hkN
                    nlinarith
                have hS0 : 0 ≤ ∑ i ∈ Finset.range N, max (x i - y') 0 :=
                  Finset.sum_nonneg (fun i _ => le_max_right _ _)
                have hmul : (N:ℝ)⁻¹ * ((k:ℝ) * y' + ∑ i ∈ Finset.range N, max (x i - y') 0) ≤
                    (N:ℝ)⁻¹ * V x N k := mul_le_mul_of_nonneg_left hVy hNinv0
                have hsplit : (N:ℝ)⁻¹ * ((k:ℝ) * y' + ∑ i ∈ Finset.range N, max (x i - y') 0) =
                    ((N:ℝ)⁻¹ * k) * y' + (N:ℝ)⁻¹ * ∑ i ∈ Finset.range N, max (x i - y') 0 := by ring
                rcases le_or_gt y' Y with hyY | hyY
                · have hU' := abs_le.1 (hU y' ⟨hy'0, hyY⟩)
                  have hle := hVlim_le t ht'' y'
                  have ha : (t - (N:ℝ)⁻¹ * k) * y' ≤ (t - (N:ℝ)⁻¹ * k) * Y :=
                    mul_le_mul_of_nonneg_left hyY (by linarith)
                  have hb : (t - (N:ℝ)⁻¹ * k) * Y ≤ η * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
                  nlinarith
                · have h1' : (N:ℝ)⁻¹ * ((k:ℝ) * y') ≥ (N:ℝ)⁻¹ * ((k:ℝ) * Y) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hyY.le (Nat.cast_nonneg k)) hNinv0
                  have h2' : t / 2 * Y ≤ ((N:ℝ)⁻¹ * k) * Y := mul_le_mul_of_nonneg_right (by linarith) hY0
                  have h3' : (N:ℝ)⁻¹ * ∑ i ∈ Finset.range N, max (x i - y') 0 ≥ 0 := mul_nonneg hNinv0 hS0
                  have h4' : Vlim ν t ≤ |Vlim ν t| := le_abs_self _
                  have e : (N:ℝ)⁻¹ * ((k:ℝ) * Y) = ((N:ℝ)⁻¹ * k) * Y := by ring
                  have e' : (N:ℝ)⁻¹ * ((k:ℝ) * y') = ((N:ℝ)⁻¹ * k) * y' := by ring
                  linarith
              · intro b' hb'
                have hδ : 0 < b' - Vlim ν t := by linarith
                obtain ⟨δ, hδdef⟩ : ∃ δ, δ = b' - Vlim ν t := ⟨_, rfl⟩
                obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show q t < q t + δ/4 by linarith)
                have hqt0 : 0 ≤ q t := hQnn (1 - t)
                have hr0 : (0:ℝ) ≤ r := by linarith
                have hGl := abs_le.1 (hGlip (r:ℝ) (q t))
                have hrq : |(r:ℝ) - q t| = r - q t := abs_of_nonneg (by linarith)
                rw [hrq] at hGl
                have htr : t * ((r:ℝ) - q t) ≤ (r:ℝ) - q t := mul_le_of_le_one_left (by linarith) h1.le
                filter_upwards [(hlaw r).eventually (gt_mem_nhds (show ∫ z, max (z - (r:ℝ)) 0 ∂ν <
                    ∫ z, max (z - (r:ℝ)) 0 ∂ν + δ/4 by linarith)), eventually_ge_atTop 1] with N hN hN1
                obtain ⟨hk1', hk2', hkN⟩ := hkf N
                set k := ⌊(N:ℝ) * t⌋₊ with hkdef
                have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
                have hNinv0 : 0 ≤ (N:ℝ)⁻¹ := inv_nonneg.2 hNpos.le
                have hr1' : (N:ℝ)⁻¹ * k ≤ t := by
                  rw [inv_mul_le_iff₀ hNpos]; linarith
                have hV := hVle x N k (r:ℝ) hkN
                have hmul : (N:ℝ)⁻¹ * V x N k ≤
                    (N:ℝ)⁻¹ * ((k:ℝ) * r + ∑ i ∈ Finset.range N, max (x i - r) 0) :=
                  mul_le_mul_of_nonneg_left hV hNinv0
                have hsplit : (N:ℝ)⁻¹ * ((k:ℝ) * r + ∑ i ∈ Finset.range N, max (x i - r) 0) =
                    ((N:ℝ)⁻¹ * k) * r + (N:ℝ)⁻¹ * ∑ i ∈ Finset.range N, max (x i - r) 0 := by ring
                have hkr : ((N:ℝ)⁻¹ * k) * r ≤ t * r := mul_le_mul_of_nonneg_right hr1' hr0
                nlinarith
            filter_upwards [hgood] with ω hω
            have h := hdetV (fun i => X i ω) hω.1 hω.2
            refine h.congr' (Filter.Eventually.of_forall (fun N => ?_))
            simp only [Vbar]
            rw [div_eq_inv_mul]
          have hcbarR : ∀ t ∈ Set.Icc (0:ℝ) 1,
              TendstoInMeasure P (fun N ω => cbar c (fun i => X i ω) N t) atTop
                (fun _ => t * m) := by
            set B0 := max M Mc with hB0def
            have hB0 : 0 ≤ B0 := le_trans hM0 (le_max_left _ _)
            -- prefix weak law for indicator weights
            have hpreB : ∀ (w : ℕ → ℝ) (W : ℝ), (∀ i, |w i| ≤ W) → ∀ (B : Set ℝ), MeasurableSet B →
                ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ ε : ℝ, 0 < ε →
                Tendsto (fun N : ℕ => P {ω | ε ≤ |(∑ i ∈ Finset.range ⌊(N:ℝ) * s⌋₊,
                  w i * B.indicator 1 (X i ω)) / N -
                  (∑ i ∈ Finset.range ⌊(N:ℝ) * s⌋₊, w i) * ν.real B / N|}) atTop (𝓝 0) := by
              intro w W hW B hB s hs0 hs1 ε hε
              have hW0 : 0 ≤ W := le_trans (abs_nonneg _) (hW 0)
              have h0 := hwlln (fun i z => w i * B.indicator 1 z) W
                (fun i => measurable_const.mul (measurable_one.indicator hB))
                (fun i z => by
                  rw [abs_mul]
                  have : |B.indicator (1 : ℝ → ℝ) z| ≤ 1 := by
                    by_cases hz : z ∈ B <;> simp [Set.indicator, hz]
                  calc |w i| * |B.indicator 1 z| ≤ W * 1 :=
                        mul_le_mul (hW i) this (abs_nonneg _) hW0
                    _ = W := mul_one W) ε hε
              have hE : ∀ i, ∫ ω', w i * B.indicator 1 (X i ω') ∂P = w i * ν.real B := by
                intro i
                rw [integral_const_mul]
                congr 1
                have : ∫ ω', B.indicator (1 : ℝ → ℝ) (X i ω') ∂P = ∫ z, B.indicator (1 : ℝ → ℝ) z ∂ν := by
                  rw [← hXlaw i, integral_map (hXm i).aemeasurable
                    ((measurable_one.indicator hB).aestronglyMeasurable)]
                rw [this, integral_indicator_one hB]
              simp only [hE, ← Finset.sum_mul] at h0
              rcases hs0.eq_or_lt with hs | hs
              · subst hs
                have : ∀ N : ℕ, {ω | ε ≤ |(∑ i ∈ Finset.range ⌊(N:ℝ) * 0⌋₊,
                    w i * B.indicator 1 (X i ω)) / N -
                    (∑ i ∈ Finset.range ⌊(N:ℝ) * 0⌋₊, w i) * ν.real B / N|} = ∅ := by
                  intro N; ext ω; simp [not_le.2 hε]
                simp only [this, measure_empty]; exact tendsto_const_nhds
              have hL : Tendsto (fun N : ℕ => ⌊(N:ℝ) * s⌋₊) atTop atTop :=
                tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
              have h1 := h0.comp hL
              refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
                (Eventually.of_forall fun _ => by simp) ?_
              filter_upwards [hL.eventually_ge_atTop 1] with N hN
              apply measure_mono
              intro ω hω
              simp only [Set.mem_setOf_eq, Function.comp] at hω ⊢
              have hLpos : (0:ℝ) < (⌊(N:ℝ) * s⌋₊ : ℕ) := by exact_mod_cast hN
              have hLN : ((⌊(N:ℝ) * s⌋₊ : ℕ) : ℝ) ≤ N := by
                calc ((⌊(N:ℝ) * s⌋₊ : ℕ) : ℝ) ≤ (N:ℝ) * s := Nat.floor_le (by positivity)
                  _ ≤ N := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
              rw [div_sub_div_same, abs_div, abs_of_pos (lt_of_lt_of_le hLpos hLN)] at hω
              rw [div_sub_div_same, abs_div, abs_of_pos hLpos]
              exact le_trans hω (div_le_div_of_nonneg_left (abs_nonneg _) hLpos hLN)
            have hcnt : ∀ s : ℝ, 0 ≤ s → Tendsto (fun N : ℕ =>
                (∑ i ∈ Finset.range ⌊(N:ℝ) * s⌋₊, (1:ℝ)) / N) atTop (𝓝 s) := by
              intro s hs
              have h := (tendsto_nat_floor_mul_div_atTop hs).comp tendsto_natCast_atTop_atTop
              refine h.congr (fun N => ?_)
              simp [Function.comp, mul_comm]
            have hdetpre : ∀ s : ℝ, 0 ≤ s → Tendsto (fun N : ℕ =>
                (∑ i ∈ Finset.range ⌊(N:ℝ) * s⌋₊, c i) / N) atTop (𝓝 (s * m)) := by
              intro s hs0
              rcases hs0.eq_or_lt with hs | hs
              · subst hs; simp
              have hL : Tendsto (fun N : ℕ => ⌊(N:ℝ) * s⌋₊) atTop atTop :=
                tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hs)
              have h1 := (hdet id continuous_id).comp hL
              have hm' : ∫ a, id a ∂κ = m := by simp [hm_def, meanCost]
              rw [hm'] at h1
              have h2 := hcnt s hs0
              have h3 := h2.mul h1
              rw [show s * m = s * m from rfl]
              refine h3.congr' ?_
              filter_upwards [hL.eventually_ge_atTop 1] with N hN
              have hLpos : ((⌊(N:ℝ) * s⌋₊ : ℕ) : ℝ) ≠ 0 := by
                have : (0:ℝ) < (⌊(N:ℝ) * s⌋₊ : ℕ) := by exact_mod_cast hN
                exact this.ne'
              simp only [Function.comp, id, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
              field_simp
            intro t ht
            by_cases ht0 : t = 0
            · subst ht0
              have hC : ∀ N ω, cbar c (fun i => X i ω) N 0 = 0 := by
                intro N ω; simp [cbar, cost, topSet]
              intro ε hε; simp [hC, not_le.2 hε]
            have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            set u := 1 - t with hu_def
            have hu1 : u < 1 := by linarith
            have hu0 : 0 ≤ u := by linarith [ht.2]
            set a := Q u with ha_def
            have ha0 : 0 ≤ a := hQnn u
            have hFa : u ≤ F a := by
              have hlim : Tendsto (fun z => F z) (𝓝[>] a) (𝓝 (F a)) :=
                ((cdf ν).right_continuous a).mono Set.Ioi_subset_Ici_self
              apply ge_of_tendsto hlim
              filter_upwards [self_mem_nhdsWithin] with z hz
              have hlt : Q u < z := hz
              obtain ⟨y, hy, hyz⟩ := exists_lt_of_csInf_lt (hne u hu1) hlt
              exact le_trans hy.2 ((cdf ν).mono hyz.le)
            have hFy : ∀ y < a, F y ≤ u := by
              intro y hy
              rcases lt_or_ge y 0 with hy0 | hy0
              · rw [hFneg y hy0]; exact hu0
              · by_contra hcon
                push Not at hcon
                have : Q u ≤ y := csInf_le (hbdd u) ⟨hy0, hcon.le⟩
                linarith
            have hIio : ν.real (Set.Iio a) ≤ u := by
              set sq : ℕ → Set ℝ := fun n => Set.Iic (a - 1 / ((n:ℝ) + 1)) with hsq
              have hmono : Monotone sq := by
                intro n n' hnn' y hy
                simp only [hsq, Set.mem_Iic] at hy ⊢
                have : 1 / ((n':ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) :=
                  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : n + 1 ≤ n' + 1))
                linarith
              have hU : (⋃ n, sq n) = Set.Iio a := by
                ext y
                simp only [hsq, Set.mem_iUnion, Set.mem_Iic, Set.mem_Iio]
                constructor
                · rintro ⟨n, hn⟩
                  have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                  linarith
                · intro hy
                  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
                  exact ⟨n, by linarith⟩
              have h1 := tendsto_measure_iUnion_atTop (μ := ν) hmono
              rw [hU] at h1
              have h2 : ν (Set.Iio a) ≤ ENNReal.ofReal u := by
                apply le_of_tendsto' h1
                intro n
                simp only [Function.comp, hsq]
                rw [← ofReal_cdf]
                apply ENNReal.ofReal_le_ofReal
                apply hFy
                have : 0 < 1 / ((n:ℝ) + 1) := by positivity
                linarith
              exact ENNReal.toReal_le_of_le_ofReal hu0 h2
            set pgt := ν.real (Set.Ioi a) with hpgt_def
            set peq := ν.real {a} with hpeq_def
            have hpgt : pgt = 1 - F a := by
              rw [hpgt_def, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, hF_def, cdf_eq_real]
            have hIic : F a = ν.real (Set.Iio a) + peq := by
              rw [hF_def, cdf_eq_real, ← Set.Iio_union_right,
                measureReal_union (s₁ := Set.Iio a) (s₂ := {a}) (Set.disjoint_singleton_right.2 (by simp))
                  (measurableSet_singleton a)]
            have hpeq0 : 0 ≤ peq := measureReal_nonneg
            have hle1 : pgt ≤ t := by rw [hpgt]; linarith
            have hle2 : t ≤ pgt + peq := by rw [hpgt]; linarith
            obtain ⟨s, hs0, hs1, hst⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ pgt + s * peq = t := by
              rcases hpeq0.eq_or_lt with h | h
              · refine ⟨0, le_rfl, zero_le_one, ?_⟩
                rw [← h] at hle2; linarith
              · refine ⟨(t - pgt) / peq, div_nonneg (by linarith) h.le, ?_, ?_⟩
                · rw [div_le_one h]; linarith
                · field_simp; ring
            set L : ℕ → ℕ := fun N => ⌊(N:ℝ) * s⌋₊ with hL_def
            have hLN : ∀ N, L N ≤ N := by
              intro N
              have : ((L N : ℕ) : ℝ) ≤ N := by
                calc ((L N : ℕ) : ℝ) ≤ (N:ℝ) * s := Nat.floor_le (by positivity)
                  _ ≤ N := by nlinarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
              exact_mod_cast this
            set SS : ℕ → Ω → Finset ℕ := fun N ω => (Finset.range N).filter
              (fun i => a < X i ω ∨ (X i ω = a ∧ i < L N)) with hSS
            have hSdown : ∀ N ω, topSet (fun i => X i ω) N (SS N ω).card = SS N ω := by
              intro N ω
              apply hdown _ N _ (Finset.filter_subset _ _)
              intro i hi j hj hij
              simp only [hSS, Finset.mem_filter] at hi ⊢
              refine ⟨hj, ?_⟩
              rcases hi.2 with h | h <;> rcases hij with h' | h'
              · left; linarith
              · left; linarith [h'.1]
              · left; linarith [h.1]
              · right; exact ⟨h'.1.trans h.1, by omega⟩
            have hsplit : ∀ (w : ℕ → ℝ) N ω, ∑ i ∈ SS N ω, w i =
                (∑ i ∈ Finset.range N, w i * (Set.Ioi a).indicator 1 (X i ω)) +
                ∑ i ∈ Finset.range (L N), w i * ({a} : Set ℝ).indicator 1 (X i ω) := by
              intro w N ω
              have hL' : ∑ i ∈ Finset.range (L N), w i * ({a} : Set ℝ).indicator 1 (X i ω) =
                  ∑ i ∈ Finset.range N, if i < L N then w i * ({a} : Set ℝ).indicator 1 (X i ω) else 0 := by
                rw [← Finset.sum_filter]
                congr 1
                ext i; simp only [Finset.mem_range, Finset.mem_filter]
                constructor
                · intro h; exact ⟨lt_of_lt_of_le h (hLN N), h⟩
                · intro h; exact h.2
              rw [hL', ← Finset.sum_add_distrib, hSS, Finset.sum_filter]
              apply Finset.sum_congr rfl
              intro i _
              simp only [Set.indicator_apply, Set.mem_Ioi, Set.mem_singleton_iff, Pi.one_apply]
              by_cases h1 : a < X i ω
              · have : X i ω ≠ a := ne_of_gt h1
                simp [h1, this]
              · by_cases h2 : X i ω = a
                · by_cases h3 : i < L N <;> simp [h1, h2, h3]
                · simp [h1, h2]
            have hc1 : ∀ i, |c i| ≤ B0 := fun i => by
              rw [abs_of_nonneg (hcnn i).1]; exact (hcnn i).2
            have h11 : ∀ i : ℕ, |(fun _ : ℕ => (1:ℝ)) i| ≤ 1 := fun i => by simp
            -- the four random deviations
            have hA1 := fun ε hε => hpreB c B0 hc1 (Set.Ioi a) measurableSet_Ioi 1 zero_le_one le_rfl ε hε
            have hA2 := fun ε hε => hpreB c B0 hc1 {a} (measurableSet_singleton a) s hs0 hs1 ε hε
            have hC1 := fun ε hε => hpreB (fun _ => (1:ℝ)) 1 h11 (Set.Ioi a) measurableSet_Ioi 1 zero_le_one le_rfl ε hε
            have hC2 := fun ε hε => hpreB (fun _ => (1:ℝ)) 1 h11 {a} (measurableSet_singleton a) s hs0 hs1 ε hε
            simp only [mul_one, Nat.floor_natCast] at hA1 hC1
            -- deterministic limits
            have habs : ∀ (f : ℕ → ℝ) (l : ℝ), Tendsto f atTop (𝓝 l) →
                Tendsto (fun N => |f N - l|) atTop (𝓝 0) := by
              intro f l hf
              have := (hf.sub_const l).abs
              simpa using this
            have hmulr : ∀ (f : ℕ → ℝ) (l r : ℝ), Tendsto (fun N : ℕ => f N / N) atTop (𝓝 l) →
                Tendsto (fun N : ℕ => f N * r / N) atTop (𝓝 (l * r)) := by
              intro f l r h
              exact (h.mul_const r).congr (fun N => by ring)
            have dA1 : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, c i) * pgt / N) atTop (𝓝 (m * pgt)) := by
              have := hmulr _ _ pgt (hdetpre 1 zero_le_one)
              simpa only [mul_one, Nat.floor_natCast, one_mul] using this
            have dA2 : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range (L N), c i) * peq / N) atTop
                (𝓝 (s * m * peq)) := hmulr _ _ peq (hdetpre s hs0)
            have dC1 : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, (1:ℝ)) * pgt / N) atTop (𝓝 pgt) := by
              have := hmulr _ _ pgt (hcnt 1 zero_le_one)
              simpa only [mul_one, Nat.floor_natCast, one_mul] using this
            have dC2 : Tendsto (fun N : ℕ => (∑ i ∈ Finset.range (L N), (1:ℝ)) * peq / N) atTop
                (𝓝 (s * peq)) := hmulr _ _ peq (hcnt s hs0)
            have dk : Tendsto (fun N : ℕ => ((⌊(N:ℝ) * t⌋₊ : ℕ) : ℝ) / N) atTop (𝓝 t) := by
              have := hcnt t ht.1
              simpa using this
            set D : ℕ → ℝ := fun N => B0 * (|((⌊(N:ℝ) * t⌋₊ : ℕ) : ℝ) / N - t| +
                |(∑ i ∈ Finset.range N, (1:ℝ)) * pgt / N - pgt| +
                |(∑ i ∈ Finset.range (L N), (1:ℝ)) * peq / N - s * peq|) +
                |(∑ i ∈ Finset.range N, c i) * pgt / N - m * pgt| +
                |(∑ i ∈ Finset.range (L N), c i) * peq / N - s * m * peq| with hD_def
            have hD : Tendsto D atTop (𝓝 0) := by
              have := ((((habs _ _ dk).add (habs _ _ dC1)).add (habs _ _ dC2)).const_mul B0).add
                (habs _ _ dA1) |>.add (habs _ _ dA2)
              rw [show (0:ℝ) = B0 * (0 + 0 + 0) + 0 + 0 by ring]; exact this
            have htm : t * m = m * pgt + s * m * peq := by rw [← hst]; ring
            rw [tendstoInMeasure_iff_dist]
            intro ε hε
            set B1 := B0 + 1 with hB1
            have hB1pos : 0 < B1 := by linarith
            set η := ε / (8 * B1) with hη
            have hηpos : 0 < η := by positivity
            have hB1η : B1 * η = ε / 8 := by rw [hη]; field_simp
            have hηle : η ≤ ε / 8 := by nlinarith
            have hB0η : B0 * η ≤ ε / 8 := by nlinarith
            have hsum := (((hA1 η hηpos).add (hA2 η hηpos)).add (hC1 η hηpos)).add (hC2 η hηpos)
            simp only [add_zero] at hsum
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
              (Eventually.of_forall fun _ => by simp) ?_
            filter_upwards [hD.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by linarith)),
              eventually_ge_atTop 1] with N hDN hN1
            have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
            refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))
            intro ω hω
            by_contra hcon
            simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hcon hω
            obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hcon
            set k := ⌊(N:ℝ) * t⌋₊ with hk
            set K := (SS N ω).card with hK
            have hkN : k ≤ N := by
              have : (k : ℝ) ≤ N := by
                calc (k:ℝ) ≤ (N:ℝ) * t := Nat.floor_le (by positivity)
                  _ ≤ N := by nlinarith [ht.2]
              exact_mod_cast this
            have hKN : K ≤ N := by
              have := Finset.card_le_card (Finset.filter_subset
                (fun i => a < X i ω ∨ (X i ω = a ∧ i < L N)) (Finset.range N))
              simpa [hK, hSS] using this
            have hlip := hcostlip (fun i => X i ω) N k K hkN hKN
            have hcK : cost c (fun i => X i ω) N K =
                (∑ i ∈ Finset.range N, c i * (Set.Ioi a).indicator 1 (X i ω)) +
                ∑ i ∈ Finset.range (L N), c i * ({a} : Set ℝ).indicator 1 (X i ω) := by
              rw [← hsplit c N ω]; unfold cost; rw [hK, hSdown N ω]
            have hKr : (K : ℝ) =
                (∑ i ∈ Finset.range N, (1:ℝ) * (Set.Ioi a).indicator (1 : ℝ → ℝ) (X i ω)) +
                ∑ i ∈ Finset.range (L N), (1:ℝ) * ({a} : Set ℝ).indicator (1 : ℝ → ℝ) (X i ω) := by
              rw [← hsplit (fun _ => (1:ℝ)) N ω, hK, Finset.cast_card]
            have hcb : cbar c (fun i => X i ω) N t = cost c (fun i => X i ω) N k / N := rfl
            rw [hcb, Real.dist_eq] at hω
            set A1 := ∑ i ∈ Finset.range N, c i * (Set.Ioi a).indicator 1 (X i ω) with hA1d
            set A2 := ∑ i ∈ Finset.range (L N), c i * ({a} : Set ℝ).indicator 1 (X i ω) with hA2d
            set C1 := ∑ i ∈ Finset.range N, (1:ℝ) * (Set.Ioi a).indicator (1 : ℝ → ℝ) (X i ω) with hC1d
            set C2 := ∑ i ∈ Finset.range (L N), (1:ℝ) * ({a} : Set ℝ).indicator (1 : ℝ → ℝ) (X i ω) with hC2d
            set ck := cost c (fun i => X i ω) N k with hck
            set cK := cost c (fun i => X i ω) N K with hcKd
            set EA1 := (∑ i ∈ Finset.range N, c i) * pgt / N
            set EA2 := (∑ i ∈ Finset.range (L N), c i) * peq / N
            set EC1 := (∑ i ∈ Finset.range N, (1:ℝ)) * pgt / N
            set EC2 := (∑ i ∈ Finset.range (L N), (1:ℝ)) * peq / N
            have e1 : |ck / N - cK / N| ≤ B0 * |(k:ℝ) / N - K / N| := by
              rw [div_sub_div_same, div_sub_div_same, abs_div, abs_div, abs_of_pos hNpos, ← mul_div_assoc]
              exact div_le_div_of_nonneg_right hlip hNpos.le
            have e2 : |(k:ℝ) / N - K / N| ≤ |(k:ℝ) / N - t| + |C1 / N - EC1| + |EC1 - pgt| +
                |C2 / N - EC2| + |EC2 - s * peq| := by
              have hKN' : (K:ℝ) / N = C1 / N + C2 / N := by rw [hKr, add_div]
              rw [hKN']
              apply abs_le.2; constructor
              · linarith [le_abs_self ((k:ℝ) / N - t), neg_abs_le ((k:ℝ) / N - t),
                  le_abs_self (C1 / N - EC1), neg_abs_le (C1 / N - EC1),
                  le_abs_self (EC1 - pgt), neg_abs_le (EC1 - pgt),
                  le_abs_self (C2 / N - EC2), neg_abs_le (C2 / N - EC2),
                  le_abs_self (EC2 - s * peq), neg_abs_le (EC2 - s * peq)]
              · linarith [le_abs_self ((k:ℝ) / N - t), neg_abs_le ((k:ℝ) / N - t),
                  le_abs_self (C1 / N - EC1), neg_abs_le (C1 / N - EC1),
                  le_abs_self (EC1 - pgt), neg_abs_le (EC1 - pgt),
                  le_abs_self (C2 / N - EC2), neg_abs_le (C2 / N - EC2),
                  le_abs_self (EC2 - s * peq), neg_abs_le (EC2 - s * peq)]
            have e3 : |ck / N - t * m| ≤ |ck / N - cK / N| + |A1 / N - EA1| + |EA1 - m * pgt| +
                |A2 / N - EA2| + |EA2 - s * m * peq| := by
              have hcKN : cK / N = A1 / N + A2 / N := by rw [hcK, add_div]
              rw [htm]
              apply abs_le.2; constructor
              · linarith [le_abs_self (ck / N - cK / N), neg_abs_le (ck / N - cK / N),
                  le_abs_self (A1 / N - EA1), neg_abs_le (A1 / N - EA1),
                  le_abs_self (EA1 - m * pgt), neg_abs_le (EA1 - m * pgt),
                  le_abs_self (A2 / N - EA2), neg_abs_le (A2 / N - EA2),
                  le_abs_self (EA2 - s * m * peq), neg_abs_le (EA2 - s * m * peq)]
              · linarith [le_abs_self (ck / N - cK / N), neg_abs_le (ck / N - cK / N),
                  le_abs_self (A1 / N - EA1), neg_abs_le (A1 / N - EA1),
                  le_abs_self (EA1 - m * pgt), neg_abs_le (EA1 - m * pgt),
                  le_abs_self (A2 / N - EA2), neg_abs_le (A2 / N - EA2),
                  le_abs_self (EA2 - s * m * peq), neg_abs_le (EA2 - s * m * peq)]
            have e4 := mul_le_mul_of_nonneg_left e2 hB0
            have e5 : B0 * |C1 / N - EC1| ≤ B0 * η := mul_le_mul_of_nonneg_left r3.le hB0
            have e6 : B0 * |C2 / N - EC2| ≤ B0 * η := mul_le_mul_of_nonneg_left r4.le hB0
            have hDN' : D N = B0 * (|(k:ℝ) / N - t| + |EC1 - pgt| + |EC2 - s * peq|) +
                |EA1 - m * pgt| + |EA2 - s * m * peq| := rfl
            have e7 : B0 * (|(k:ℝ) / N - t| + |C1 / N - EC1| + |EC1 - pgt| +
                |C2 / N - EC2| + |EC2 - s * peq|) = B0 * (|(k:ℝ) / N - t| + |EC1 - pgt| + |EC2 - s * peq|)
                + B0 * |C1 / N - EC1| + B0 * |C2 / N - EC2| := by ring
            linarith
          have hcbar : ∀ t ∈ Set.Icc (0:ℝ) 1,
              TendstoInMeasure P (fun N ω => cbar c (fun i => X i ω) N t) atTop
                (fun _ => mc t) := fun t ht => by rw [hmc]; exact hcbarR t ht
          have hgc : ContinuousOn mc (Set.Icc 0 1) := by
            have : mc = fun s => s * m := funext hmc
            rw [this]; exact (continuous_id.mul continuous_const).continuousOn
          have hVcont' : ContinuousOn (Vlim (ν)) (Set.Icc 0 1) := hVcont (ν)
          have hE1 : ∀ t : ℝ, MaxFraction (fun s => Vlim (ν) s - mc s) t →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, optProfit P X c N ≤
              N * (Vlim (ν) t - mc t + ε) := by
            intro t ht
            intro ε hε
            set B := max (max M Mc) 1 with hBdef
            have hB0 : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
            have htopmono : ∀ (x : ℕ → ℝ) (N n n' : ℕ), n ≤ n' → topSet x N n ⊆ topSet x N n' := by
              intro x N n n' h i hi
              simp only [topSet, Finset.mem_filter] at hi ⊢
              exact ⟨hi.1, lt_of_lt_of_le hi.2 h⟩
            have hVmono : ∀ (x : ℕ → ℝ) (N n n' : ℕ), (∀ i, 0 ≤ x i) → n ≤ n' → V x N n ≤ V x N n' := by
              intro x N n n' hx h
              exact Finset.sum_le_sum_of_subset_of_nonneg (htopmono x N n n' h) (fun i _ _ => hx i)
            have hcmono : ∀ (x : ℕ → ℝ) (N n n' : ℕ), n ≤ n' → cost c x N n ≤ cost c x N n' := by
              intro x N n n' h
              exact Finset.sum_le_sum_of_subset_of_nonneg (htopmono x N n n' h) (fun i _ _ => (hcnn i).1)
            have hcost0 : ∀ (x : ℕ → ℝ) (N n : ℕ), 0 ≤ cost c x N n := fun x N n =>
              Finset.sum_nonneg (fun i _ => (hcnn i).1)
            have hVle : ∀ (x : ℕ → ℝ) (N n : ℕ), V x N n ≤ ∑ i ∈ Finset.range N, |x i| := by
              intro x N n
              calc V x N n ≤ ∑ i ∈ topSet x N n, |x i| := Finset.sum_le_sum (fun i _ => le_abs_self _)
                _ ≤ ∑ i ∈ Finset.range N, |x i| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => abs_nonneg _)
            have hprof : ∀ (x : ℕ → ℝ) (N : ℕ) (p : Menu), profit c x N p ≤ 0 ∨
                ∃ n, 1 ≤ n ∧ n ≤ N ∧ profit c x N p ≤ V x N n - cost c x N n := by
              intro x N p
              have hne : ({n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n}).Nonempty := by
                obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image (offered N p) (surplus x N p)
                  ⟨0, Finset.mem_insert_self _ _⟩
                exact ⟨n, hn, hmax⟩
              have hmem := Nat.sInf_mem hne
              have hch : choice x N p = sInf {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p,
                surplus x N p k ≤ surplus x N p n} := rfl
              rw [← hch] at hmem
              unfold profit
              by_cases h0 : choice x N p = 0
              · left; simp [h0]
              · right
                have h1 := hmem.1
                have h2 := hmem.2 0 (Finset.mem_insert_self _ _)
                have hV0 : surplus x N p 0 = 0 := by simp [surplus, V, topSet, price]
                simp only [offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at h1
                rcases h1 with h1 | h1
                · exact absurd h1 h0
                refine ⟨choice x N p, h1.1.1, h1.1.2, ?_⟩
                simp only [h0, if_false]
                simp only [surplus] at h2 hV0
                linarith
            have hgrid : ∀ (N K : ℕ), 0 < K → ∀ n, 1 ≤ n → n ≤ N → ∃ k < K,
                ⌊(N:ℝ) * ((k:ℝ) / K)⌋₊ ≤ n ∧ n ≤ ⌊(N:ℝ) * (((k+1 : ℕ):ℝ) / K)⌋₊ := by
              intro N K hK n hn1 hnN
              have hKr : (K:ℝ) ≠ 0 := by positivity
              have hex : ∃ j : ℕ, n ≤ ⌊(N:ℝ) * ((j:ℝ) / K)⌋₊ :=
                ⟨K, by rw [div_self hKr, mul_one, Nat.floor_natCast]; exact hnN⟩
              classical
              have hjK : Nat.find hex ≤ K :=
                Nat.find_min' hex (by rw [div_self hKr, mul_one, Nat.floor_natCast]; exact hnN)
              have hj0 : Nat.find hex ≠ 0 := by
                intro h
                have := Nat.find_spec hex
                rw [h] at this
                simp at this; omega
              obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
              have hspec := Nat.find_spec hex
              rw [hk] at hspec
              have hmin := Nat.find_min hex (show k < Nat.find hex by omega)
              refine ⟨k, by omega, by push Not at hmin; omega, hspec⟩
            -- cost uniform continuity and grid
            obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.1
              (isCompact_Icc.uniformContinuousOn_of_continuous hgc) (ε/4) (by linarith)
            obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hδ
            set K := K0 + 1 with hKdef
            have hKpos : 0 < K := Nat.succ_pos _
            have hKr : (0:ℝ) < K := by exact_mod_cast hKpos
            have hKinv : 1 / (K:ℝ) < δ := by rw [hKdef]; push_cast; exact hK0
            set tt : ℕ → ℝ := fun k => (k:ℝ) / K with htt
            have htt_mem : ∀ k, k ≤ K → tt k ∈ Set.Icc (0:ℝ) 1 := by
              intro k hk
              refine ⟨by positivity, ?_⟩
              rw [htt]; dsimp only; rw [div_le_one hKr]; exact_mod_cast hk
            set g : ℝ → ℝ := fun s => Vlim (ν) s - mc s with hg
            have hgt : g t = Vlim (ν) t - mc t := rfl
            have hg0 : 0 ≤ g t := by
              have h1 := ht.2 0 ⟨le_refl _, zero_le_one⟩
              have h0 : g 0 = 0 := by simp [hg, Vlim, hmc]
              linarith
            have hgstep : ∀ k < K, Vlim (ν) (tt (k+1)) - mc (tt k) ≤ g t + ε/4 := by
              intro k hk
              have h1 := ht.2 (tt (k+1)) (htt_mem _ (by omega))
              have hd : dist (tt (k+1)) (tt k) < δ := by
                rw [Real.dist_eq]
                have : tt (k+1) - tt k = 1 / K := by rw [htt]; dsimp only; push_cast; ring
                rw [this, abs_of_pos (by positivity)]; exact hKinv
              have h2 := hUC (tt (k+1)) (htt_mem _ (by omega)) (tt k) (htt_mem _ (by omega)) hd
              rw [Real.dist_eq] at h2
              have h3 := (abs_lt.1 h2).2
              simp only [hg] at h1
              linarith
            -- truncation
            have hcontT : ∀ m : ℝ, Continuous fun z : ℝ => max (|z| - m) 0 := fun m => by fun_prop
            have hTlim : Tendsto (fun m : ℕ => ∫ z, max (|z| - m) 0 ∂ν) atTop (𝓝 0) := by
              have h := tendsto_integral_of_dominated_convergence (μ := ν)
                (F := fun (m:ℕ) (z:ℝ) => max (|z| - m) 0) (f := fun _ => (0:ℝ)) (fun z => |z|)
                (fun m => (hcontT m).aestronglyMeasurable) (by simpa using hν1.abs)
                (fun m => Eventually.of_forall fun z => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
                  have := (Nat.cast_nonneg m : (0:ℝ) ≤ m)
                  exact max_le (by linarith) (abs_nonneg z))
                (Eventually.of_forall fun z => tendsto_const_nhds.congr' (by
                  filter_upwards [eventually_ge_atTop ⌈|z|⌉₊] with m hm
                  have h1 := Nat.le_ceil |z|
                  have h2 : (⌈|z|⌉₊:ℝ) ≤ m := by exact_mod_cast hm
                  exact (max_eq_right (by linarith)).symm))
              simpa using h
            obtain ⟨m0, hm0⟩ := (hTlim.eventually (eventually_lt_nhds
              (show (0:ℝ) < ε / (4 * (B + 1)) by positivity))).exists
            set T := ∫ z, max (|z| - (m0:ℝ)) 0 ∂ν with hTdef
            have hT0 : 0 ≤ T := integral_nonneg (fun z => le_max_right _ _)
            have hBT : B * T ≤ ε / 4 := by
              have h1 : (B + 1) * T < ε / 4 := by
                calc (B + 1) * T < (B + 1) * (ε / (4 * (B + 1))) := mul_lt_mul_of_pos_left hm0 (by linarith)
                  _ = ε / 4 := by field_simp
              nlinarith
            have hXint : ∀ i, Integrable (X i) P := by
              intro i
              have h := hν1
              rw [← hXlaw i] at h
              exact (integrable_map_measure aestronglyMeasurable_id (hXm i).aemeasurable).1 h
            have hTi : ∀ i, ∫ ω, max (|X i ω| - (m0:ℝ)) 0 ∂P = T := by
              intro i
              rw [hTdef, ← hXlaw i, integral_map (hXm i).aemeasurable (hcontT _).aestronglyMeasurable]
            have hmaxint : ∀ i, Integrable (fun ω => max (|X i ω| - (m0:ℝ)) 0) P := by
              intro i
              refine (hXint i).abs.mono' ((hcontT _).measurable.comp (hXm i)).aestronglyMeasurable
                (Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
              have := (Nat.cast_nonneg m0 : (0:ℝ) ≤ m0)
              exact max_le (by linarith) (abs_nonneg _)
            have hZnn : ∀ᵐ ω ∂P, ∀ i, 0 ≤ X i ω := by
              rw [ae_all_iff]; intro i
              have h : P (X i ⁻¹' Set.Iio 0) = 0 := by
                rw [← Measure.map_apply (hXm i) measurableSet_Iio, hXlaw i, hν0]
              rw [ae_iff]
              have : {ω | ¬ 0 ≤ X i ω} = X i ⁻¹' Set.Iio 0 := by ext ω; simp [not_le]
              rw [this]; exact h
            have hmV : ∀ N n, Measurable (fun ω => V (fun i => X i ω) N n) := fun N n =>
              hmeasV X hXm N n
            have hmC : ∀ N n, Measurable (fun ω => cost c (fun i => X i ω) N n) := fun N n =>
              hmeasV (fun i _ => c i) (fun i => measurable_const) N n
            set η := ε / 8 with hη
            have hηpos : 0 < η := by positivity
            set bad : ℕ → ENNReal := fun N => ∑ k ∈ Finset.range K,
               (P {ω | η ≤ dist (Vbar (fun i => X i ω) N (tt (k+1))) (Vlim (ν) (tt (k+1)))} +
                P {ω | η ≤ dist (cbar c (fun i => X i ω) N (tt k)) (mc (tt k))}) with hbaddef
            have hbad : Tendsto bad atTop (𝓝 0) := by
              have : (0:ENNReal) = ∑ k ∈ Finset.range K, (0 + 0) := by simp
              rw [this]
              apply tendsto_finsetSum
              intro k hk
              have hk' : k < K := Finset.mem_range.1 hk
              exact (tendstoInMeasure_iff_dist.1 (hVbar (tt (k+1)) (htt_mem _ (by omega))) η hηpos).add
                (tendstoInMeasure_iff_dist.1 (hcbar (tt k) (htt_mem _ (by omega))) η hηpos)
            set δ' := ε / (4 * (B * m0 + 1)) with hδ'
            have hBm : 0 ≤ B * (m0:ℝ) := mul_nonneg hB0 (Nat.cast_nonneg _)
            have hδ'pos : 0 < δ' := by positivity
            filter_upwards [(tendsto_order.1 hbad).2 _ (ENNReal.ofReal_pos.2 hδ'pos), eventually_ge_atTop 1]
              with N hN hN1
            have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN1
            have hNpos : (0:ℝ) < N := by linarith
            have : Nonempty {p : Menu // IsBSPMenu p} := ⟨⟨fun _ => ⊤, fun n r h => by simp at h⟩⟩
            apply ciSup_le
            rintro ⟨p, hp⟩
            set f : ℕ → Ω → ℝ := fun k ω => V (fun i => X i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊ -
              cost c (fun i => X i ω) N ⌊(N:ℝ) * tt k⌋₊ with hf
            set W : Ω → ℝ := fun ω => max 0 ((Finset.range (K0 + 1)).sup' Finset.nonempty_range_add_one
              (fun k => f k ω)) with hW
            have hWm : Measurable W :=
              measurable_const.max (Finset.measurable_range_sup'' (fun k _ => (hmV N _).sub (hmC N _)))
            have hle : ∀ᵐ ω ∂P, profit c (fun i => X i ω) N p ≤ W ω := by
              filter_upwards [hZnn] with ω hω
              have hx : ∀ i, 0 ≤ X i ω := fun i => hω i
              rcases hprof (fun i => X i ω) N p with h | ⟨n, hn1, hnN, h⟩
              · exact le_trans h (le_max_left _ _)
              · obtain ⟨k, hk, hk1, hk2⟩ := hgrid N K hKpos n hn1 hnN
                refine le_trans h (le_trans ?_ (le_max_right _ _))
                refine le_trans ?_ (Finset.le_sup' (fun k => f k ω) (Finset.mem_range.2 hk))
                have h1 := hVmono (fun i => X i ω) N n _ hx hk2
                have h2 := hcmono (fun i => X i ω) N _ n hk1
                simp only [hf]
                linarith
            have hWle : ∀ ω, W ω ≤ B * ∑ i ∈ Finset.range N, |X i ω| := by
              intro ω
              have hS : 0 ≤ B * ∑ i ∈ Finset.range N, |X i ω| :=
                mul_nonneg hB0 (Finset.sum_nonneg fun i _ => abs_nonneg _)
              refine max_le hS (Finset.sup'_le _ _ fun k _ => ?_)
              have h1 := hVle (fun i => X i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊
              have h2 := hcost0 (fun i => X i ω) N ⌊(N:ℝ) * tt k⌋₊
              have h3 : ∑ i ∈ Finset.range N, |X i ω| ≤ B * ∑ i ∈ Finset.range N, |X i ω| := by
                rw [Finset.mul_sum]
                refine Finset.sum_le_sum fun i _ => ?_
                exact le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _)
              simp only [hf]
              linarith
            have hWint : Integrable W P := by
              refine Integrable.mono' ((integrable_finsetSum (Finset.range N) fun i _ => (hXint i).abs).const_mul B)
                hWm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
              rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
              exact hWle ω
            have hEP : expProfit P X c N p ≤ ∫ ω, W ω ∂P := by
              simp only [expProfit]
              by_cases hint : Integrable (fun ω => profit c (fun n => X n ω) N p) P
              · exact integral_mono_ae hint hWint hle
              · rw [integral_undef hint]; exact integral_nonneg fun ω => le_max_left _ _
            set G : Set Ω := {ω | ∀ k ∈ Finset.range K,
              dist (Vbar (fun i => X i ω) N (tt (k+1))) (Vlim (ν) (tt (k+1))) < η ∧
              dist (cbar c (fun i => X i ω) N (tt k)) (mc (tt k)) < η} with hG
            have hGm : MeasurableSet G := by
              have hGeq : G = ⋂ k ∈ Finset.range K,
                  ({ω | dist (Vbar (fun i => X i ω) N (tt (k+1))) (Vlim (ν) (tt (k+1))) < η} ∩
                   {ω | dist (cbar c (fun i => X i ω) N (tt k)) (mc (tt k)) < η}) := by
                ext ω; simp only [hG, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
              rw [hGeq]
              refine Finset.measurableSet_biInter _ fun k _ =>
                (measurableSet_lt ?_ measurable_const).inter (measurableSet_lt ?_ measurable_const)
              · exact ((hmV N _).div_const _).dist measurable_const
              · exact ((hmC N _).div_const _).dist measurable_const
            have hGc : P Gᶜ ≤ bad N := by
              have hsub : Gᶜ ⊆ ⋃ k ∈ Finset.range K,
                  ({ω | η ≤ dist (Vbar (fun i => X i ω) N (tt (k+1))) (Vlim (ν) (tt (k+1)))} ∪
                   {ω | η ≤ dist (cbar c (fun i => X i ω) N (tt k)) (mc (tt k))}) := by
                intro ω hω
                simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hω
                obtain ⟨k, hk, h⟩ := hω
                simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
                exact ⟨k, hk, h⟩
              exact le_trans (measure_mono hsub) (le_trans (measure_biUnion_finset_le _ _)
                (Finset.sum_le_sum fun k _ => measure_union_le _ _))
            have hreal : P.real Gᶜ ≤ δ' :=
              ENNReal.toReal_le_of_le_ofReal hδ'pos.le (le_trans hGc hN.le)
            set R : Ω → ℝ := fun ω => (N:ℝ) * (g t + ε/2) + Gᶜ.indicator (fun _ => B * N * m0) ω +
              B * ∑ i ∈ Finset.range N, max (|X i ω| - (m0:ℝ)) 0 with hR
            have hWR : ∀ ω, W ω ≤ R ω := by
              intro ω
              have hg2 : 0 ≤ (N:ℝ) * (g t + ε/2) := mul_nonneg hNpos.le (by linarith)
              have hsum0 : 0 ≤ B * ∑ i ∈ Finset.range N, max (|X i ω| - (m0:ℝ)) 0 :=
                mul_nonneg hB0 (Finset.sum_nonneg fun i _ => le_max_right _ _)
              by_cases hωG : ω ∈ G
              · have hind : Gᶜ.indicator (fun _ => B * N * m0) ω = 0 :=
                  Set.indicator_of_notMem (by simpa using hωG) _
                simp only [hR, hind]
                refine le_trans ?_ (by linarith : (N:ℝ) * (g t + ε/2) ≤ _)
                refine max_le hg2 (Finset.sup'_le _ _ fun k hk => ?_)
                obtain ⟨h1, h2⟩ := hωG k hk
                rw [Real.dist_eq] at h1 h2
                have a1 := (abs_lt.1 h1).2
                have a2 := (abs_lt.1 h2).1
                simp only [Vbar, cbar] at a1 a2
                have hs := hgstep k (Finset.mem_range.1 hk)
                have key : V (fun i => X i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊ / N -
                    cost c (fun i => X i ω) N ⌊(N:ℝ) * tt k⌋₊ / N ≤ g t + ε/2 := by linarith
                have e : f k ω = N * (V (fun i => X i ω) N ⌊(N:ℝ) * tt (k+1)⌋₊ / N -
                    cost c (fun i => X i ω) N ⌊(N:ℝ) * tt k⌋₊ / N) := by
                  simp only [hf]; field_simp
                rw [e]
                exact mul_le_mul_of_nonneg_left key hNpos.le
              · have hind : Gᶜ.indicator (fun _ => B * N * m0) ω = B * N * m0 := Set.indicator_of_mem hωG _
                simp only [hR, hind]
                have h1 := hWle ω
                have h2 : ∑ i ∈ Finset.range N, |X i ω| ≤
                    ∑ i ∈ Finset.range N, ((m0:ℝ) + max (|X i ω| - m0) 0) :=
                  Finset.sum_le_sum fun i _ => by have := le_max_left (|X i ω| - m0) 0; linarith
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
                have h3 := mul_le_mul_of_nonneg_left h2 hB0
                nlinarith
            have i1 : Integrable (fun _ : Ω => (N:ℝ) * (g t + ε/2)) P := integrable_const _
            have i2 : Integrable (Gᶜ.indicator (fun _ => B * (N:ℝ) * m0)) P :=
              (integrable_const _).indicator hGm.compl
            have i3 : Integrable (fun ω => B * ∑ i ∈ Finset.range N, max (|X i ω| - (m0:ℝ)) 0) P :=
              (integrable_finsetSum (Finset.range N) fun i _ => hmaxint i).const_mul B
            have hRint : Integrable R P := (i1.add i2).add i3
            have hI : ∫ ω, R ω ∂P = (N:ℝ) * (g t + ε/2) + P.real Gᶜ * (B * N * m0) + B * (N * T) := by
              have e3 : ∫ ω, B * ∑ i ∈ Finset.range N, max (|X i ω| - (m0:ℝ)) 0 ∂P = B * (N * T) := by
                rw [integral_const_mul, integral_finsetSum _ (fun i _ => hmaxint i)]
                simp [hTi]
              have i12 : Integrable (fun ω => (N:ℝ) * (g t + ε/2) + Gᶜ.indicator (fun _ => B * (N:ℝ) * m0) ω) P :=
                i1.add i2
              simp only [hR]
              rw [integral_add i12 i3, integral_add i1 i2, e3, integral_indicator_const _ hGm.compl]
              simp
            have hq1 : P.real Gᶜ * (B * m0) ≤ ε / 4 := by
              calc P.real Gᶜ * (B * m0) ≤ δ' * (B * m0) := mul_le_mul_of_nonneg_right hreal hBm
                _ ≤ δ' * (B * m0 + 1) := by nlinarith
                _ = ε / 4 := by rw [hδ']; field_simp
            have hWI := integral_mono hWint hRint hWR
            rw [hI] at hWI
            have h4 : P.real Gᶜ * (B * N * m0) = N * (P.real Gᶜ * (B * m0)) := by ring
            have h5 : B * (N * T) = N * (B * T) := by ring
            have h6 := mul_le_mul_of_nonneg_left hq1 hNpos.le
            have h7 := mul_le_mul_of_nonneg_left hBT hNpos.le
            rw [← hgt]
            nlinarith
          have hE2 : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < Vlim (ν) t - mc t →
              ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
              N * (Vlim (ν) t - mc t - ε) ≤ optProfit P X c N := by
            intro t ht0 ht1 hpos
            have hprofle : ∀ (x : ℕ → ℝ) (N : ℕ) (p : Menu), profit c x N p ≤ ∑ i ∈ Finset.range N, |x i| := by
              intro x N p
              have hne : ({n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n}).Nonempty := by
                obtain ⟨n, hn, hmax⟩ := (offered N p).exists_max_image (surplus x N p) ⟨0, Finset.mem_insert_self _ _⟩
                exact ⟨n, hn, hmax⟩
              have hmem := Nat.sInf_mem hne
              have h0 : surplus x N p 0 = 0 := by simp [surplus, V, topSet, price]
              have hs := hmem.2 0 (Finset.mem_insert_self _ _)
              rw [h0] at hs
              have hV : ∀ n, V x N n ≤ ∑ i ∈ Finset.range N, |x i| := by
                intro n
                unfold V
                calc ∑ i ∈ topSet x N n, x i ≤ ∑ i ∈ topSet x N n, |x i| := Finset.sum_le_sum (fun i _ => le_abs_self _)
                  _ ≤ ∑ i ∈ Finset.range N, |x i| :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => abs_nonneg _)
              have hC : ∀ n, 0 ≤ cost c x N n := fun n => Finset.sum_nonneg (fun i _ => (hcnn i).1)
              unfold profit
              split_ifs with hch
              · exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
              · have : choice x N p = sInf {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n} := rfl
                rw [← this] at hs
                unfold surplus at hs
                linarith [hV (choice x N p), hC (choice x N p)]
            have hprofeq : ∀ (x : ℕ → ℝ) (N m : ℕ) (pr : ℝ), 1 ≤ m → m ≤ N →
                profit c x N (singleSizeMenu m pr) = if pr < V x N m then pr - cost c x N m else 0 := by
              intro x N m pr hm1 hmN
              set p := singleSizeMenu m pr with hp
              have hoff : ∀ k, k ∈ offered N p ↔ k = 0 ∨ k = m := by
                intro k
                simp only [offered, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc, hp, singleSizeMenu]
                constructor
                · rintro (h | ⟨_, h⟩)
                  · exact Or.inl h
                  · right; by_contra hk; simp [hk] at h
                · rintro (h | h)
                  · exact Or.inl h
                  · right; subst h; exact ⟨⟨hm1, hmN⟩, by simp⟩
              have hm0 : m ≠ 0 := by omega
              have h0 : surplus x N p 0 = 0 := by simp [surplus, V, topSet, price]
              have hsm : surplus x N p m = V x N m - pr := by
                simp [surplus, price, hm0, hp, singleSizeMenu]
              have hch : choice x N p = if pr < V x N m then m else 0 := by
                unfold choice
                split_ifs with h
                · have hmA : m ∈ {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n} := by
                    refine ⟨(hoff m).2 (Or.inr rfl), fun k hk => ?_⟩
                    rcases (hoff k).1 hk with rfl | rfl
                    · rw [h0, hsm]; linarith
                    · exact le_rfl
                  apply le_antisymm (Nat.sInf_le hmA)
                  apply le_csInf ⟨m, hmA⟩
                  intro n hn
                  rcases (hoff n).1 hn.1 with rfl | rfl
                  · have := hn.2 m ((hoff m).2 (Or.inr rfl))
                    rw [h0, hsm] at this; linarith
                  · exact le_rfl
                · have h0A : 0 ∈ {n : ℕ | n ∈ offered N p ∧ ∀ k ∈ offered N p, surplus x N p k ≤ surplus x N p n} := by
                    refine ⟨(hoff 0).2 (Or.inl rfl), fun k hk => ?_⟩
                    rcases (hoff k).1 hk with rfl | rfl
                    · exact le_rfl
                    · rw [h0, hsm]; linarith
                  exact Nat.le_zero.1 (Nat.sInf_le h0A)
              by_cases hpr : pr < V x N m
              · rw [if_pos hpr] at hch ⊢
                unfold profit; rw [hch, if_neg hm0]; simp [price, hm0, hp, singleSizeMenu]
              · rw [if_neg hpr] at hch ⊢
                unfold profit; rw [hch, if_pos rfl]
            have hXint : ∀ i, Integrable (X i) P := by
              intro i
              have h1 : Integrable id (Measure.map (X i) P) := by rw [hXlaw i]; exact hν1
              exact (integrable_map_measure measurable_id.aestronglyMeasurable (hXm i).aemeasurable).1 h1
            have hbdd : ∀ N : ℕ, BddAbove (Set.range (fun p : {p : Menu // IsBSPMenu p} =>
                expProfit P X c N p.1)) := by
              intro N
              have hSint : Integrable (fun ω => ∑ i ∈ Finset.range N, |X i ω|) P :=
                integrable_finsetSum _ (fun i _ => (hXint i).abs)
              refine ⟨∫ ω, ∑ i ∈ Finset.range N, |X i ω| ∂P, ?_⟩
              rintro _ ⟨p, rfl⟩
              unfold expProfit
              by_cases hi : Integrable (fun ω => profit c (fun n => X n ω) N p.1) P
              · exact integral_mono hi hSint (fun ω => hprofle _ N p.1)
              · dsimp only
                rw [integral_undef hi]
                exact integral_nonneg (fun ω => Finset.sum_nonneg (fun i _ => abs_nonneg _))
            have hcost0 : 0 ≤ mc t := by
              by_contra hneg
              push Not at hneg
              have h := (tendstoInMeasure_iff_dist.1 (hcbar t ⟨ht0.le, ht1⟩)) (-mc t) (by linarith)
              have huniv : ∀ N : ℕ, P {ω | -mc t ≤ dist (cbar c (fun i => X i ω) N t) (mc t)} = 1 := by
                intro N
                have : {ω | -mc t ≤ dist (cbar c (fun i => X i ω) N t) (mc t)} = Set.univ := by
                  ext ω
                  simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
                  have hcb : 0 ≤ cbar c (fun i => X i ω) N t :=
                    div_nonneg (Finset.sum_nonneg (fun i _ => (hcnn i).1)) (Nat.cast_nonneg _)
                  rw [Real.dist_eq]
                  exact le_trans (by linarith) (le_abs_self _)
                rw [this, measure_univ]
              simp only [huniv] at h
              exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
            set g := Vlim (ν) t - mc t with hg
            suffices key : ∀ ε : ℝ, 0 < ε → ε ≤ g → ∀ᶠ N : ℕ in atTop,
                N * (g - ε) ≤ optProfit P X c N by
              intro ε hε
              filter_upwards [key (min ε g) (lt_min hε hpos) (min_le_right _ _)] with N hN
              refine le_trans ?_ hN
              exact mul_le_mul_of_nonneg_left (by linarith [min_le_left ε g]) (Nat.cast_nonneg _)
            intro ε hε hεg
            set Mx := max M Mc with hMxdef
            have hMx0 : 0 ≤ Mx := le_trans hM0 (le_max_left _ _)
            set δ := ε / 4 with hδdef
            have hδ : 0 < δ := by positivity
            set Vt := Vlim (ν) t with hVt
            set Ct := mc t with hCt
            set K := g - 2 * δ + Mx with hK
            have hKpos : 0 < K := by rw [hK]; linarith
            set η := δ / K with hη
            have hηpos : 0 < η := div_pos hδ hKpos
            have hKη : K * η = δ := by rw [hη]; field_simp
            have hconv := ((tendstoInMeasure_iff_dist.1 (hVbar t ⟨ht0.le, ht1⟩)) δ hδ).add ((tendstoInMeasure_iff_dist.1 (hcbar t ⟨ht0.le, ht1⟩)) δ hδ)
            rw [add_zero] at hconv
            have hev := (tendsto_order.1 hconv).2 (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hηpos)
            filter_upwards [hev, eventually_ge_atTop (⌈1 / t⌉₊ + 1)] with N hN hNbig
            have hN1 : (1:ℝ) ≤ N := by
              have : 1 ≤ N := by omega
              exact_mod_cast this
            have hNpos : (0:ℝ) < N := by linarith
            set m := ⌊(N:ℝ) * t⌋₊ with hm
            have hm1 : 1 ≤ m := by
              rw [hm, Nat.one_le_floor_iff]
              have h1 : 1 / t ≤ (⌈1 / t⌉₊ : ℝ) := Nat.le_ceil _
              have h2 : ((⌈1 / t⌉₊ : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hNbig
              have h3 : 1 / t * t = 1 := by field_simp
              nlinarith
            have hmN : m ≤ N := by
              rw [hm]
              apply Nat.floor_le_of_le
              nlinarith
            set pr := (N:ℝ) * (Vt - δ) with hprdef
            have hpr0 : 0 ≤ pr := mul_nonneg hNpos.le (by rw [hVt]; linarith)
            have hBSP : IsBSPMenu (singleSizeMenu m pr) := by
              intro n r hr
              unfold singleSizeMenu at hr
              split_ifs at hr
              · rw [← WithTop.coe_eq_coe.1 hr]; exact hpr0
              · exact absurd hr WithTop.top_ne_coe
            set x : Ω → ℕ → ℝ := fun ω i => X i ω with hx
            have hVm : Measurable (fun ω => V (x ω) N m) := hmeasV X hXm N m
            have hCm : Measurable (fun ω => cost c (x ω) N m) := hmeasV (fun i _ => c i)
              (fun i => measurable_const) N m
            set f : Ω → ℝ := fun ω => if pr < V (x ω) N m then pr - cost c (x ω) N m else 0 with hf
            have hcostle : ∀ ω, cost c (x ω) N m ≤ N * Mx := by
              intro ω
              calc cost c (x ω) N m ≤ ∑ i ∈ Finset.range N, c i :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => (hcnn i).1)
                _ ≤ ∑ i ∈ Finset.range N, Mx := Finset.sum_le_sum (fun i _ => (hcnn i).2)
                _ = N * Mx := by simp
            have hcost0' : ∀ ω, 0 ≤ cost c (x ω) N m := fun ω => Finset.sum_nonneg (fun i _ => (hcnn i).1)
            have hfm : Measurable f := Measurable.ite (measurableSet_lt measurable_const hVm)
              (measurable_const.sub hCm) measurable_const
            have hfint : Integrable f P := by
              refine ⟨hfm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := pr + N * Mx) (ae_of_all _ (fun ω => ?_))⟩
              rw [Real.norm_eq_abs, hf]
              dsimp only
              split_ifs
              · rw [abs_le]; constructor <;> linarith [hcostle ω, hcost0' ω]
              · rw [abs_zero]; nlinarith
            set bad := {ω | ¬ (Vt - δ < V (x ω) N m / N ∧ cost c (x ω) N m / N < Ct + δ)} with hbad
            have hbadm : MeasurableSet bad :=
              ((measurableSet_lt measurable_const (hVm.div_const _)).inter
                (measurableSet_lt (hCm.div_const _) measurable_const)).compl
            have hlow : ∀ ω, N * (g - 2 * δ) - N * K * bad.indicator 1 ω ≤ f ω := by
              intro ω
              by_cases hb : ω ∈ bad
              · rw [Set.indicator_of_mem hb, Pi.one_apply, hK, hf]
                dsimp only
                split_ifs
                · nlinarith [hcostle ω]
                · nlinarith
              · rw [Set.indicator_of_notMem hb, mul_zero, sub_zero]
                simp only [hbad, Set.mem_setOf_eq, not_not] at hb
                obtain ⟨h1, h2⟩ := hb
                rw [lt_div_iff₀ hNpos] at h1
                rw [div_lt_iff₀ hNpos] at h2
                have hlt : pr < V (x ω) N m := by rw [hprdef]; linarith
                rw [hf]; dsimp only; rw [if_pos hlt, hprdef, hg]
                nlinarith
            have hbadle : P bad ≤ P {ω | δ ≤ dist (Vbar (fun i => X i ω) N t) Vt} +
                P {ω | δ ≤ dist (cbar c (fun i => X i ω) N t) Ct} := by
              refine le_trans (measure_mono ?_) (measure_union_le _ _)
              intro ω hω
              simp only [hbad, Set.mem_setOf_eq, not_and_or, not_lt] at hω
              simp only [Set.mem_union, Set.mem_setOf_eq, Real.dist_eq]
              rcases hω with h | h
              · left
                have : Vbar (fun i => X i ω) N t = V (x ω) N m / N := rfl
                rw [this, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
              · right
                have : cbar c (fun i => X i ω) N t = cost c (x ω) N m / N := rfl
                rw [this]; exact le_trans (by linarith) (le_abs_self _)
            have hPbad : P.real bad ≤ η := by
              apply ENNReal.toReal_le_of_le_ofReal hηpos.le
              exact le_trans hbadle hN.le
            have hI : Integrable (fun ω => (N:ℝ) * K * bad.indicator (1 : Ω → ℝ) ω) P :=
              ((integrable_const (1:ℝ)).indicator hbadm).const_mul _
            have hint2 : ∫ ω, (N * (g - 2 * δ) - N * K * bad.indicator 1 ω) ∂P = N * (g - 2 * δ) - N * K * P.real bad := by
              rw [integral_sub (integrable_const _) hI, integral_const, integral_const_mul, integral_indicator_one hbadm]
              simp
            have hmono : ∫ ω, (N * (g - 2 * δ) - N * K * bad.indicator 1 ω) ∂P ≤ ∫ ω, f ω ∂P :=
              integral_mono ((integrable_const _).sub hI) hfint hlow
            have hexp : expProfit P X c N (singleSizeMenu m pr) = ∫ ω, f ω ∂P := by
              unfold expProfit
              congr 1
              funext ω
              exact hprofeq _ N m pr hm1 hmN
            have hle := le_ciSup (hbdd N) (⟨singleSizeMenu m pr, hBSP⟩ : {p : Menu // IsBSPMenu p})
            have : optProfit P X c N ≥ ∫ ω, f ω ∂P := by
              rw [← hexp]; exact hle
            have hKP : K * P.real bad ≤ δ := by rw [← hKη]; exact mul_le_mul_of_nonneg_left hPbad hKpos.le
            have : N * (K * P.real bad) ≤ N * δ := mul_le_mul_of_nonneg_left hKP hNpos.le
            nlinarith
          refine ⟨fun t ht => ⟨hVbar t ht, hcbarR t ht⟩, ⟨htstar01, h2⟩, h3, ?_⟩
          intro hgpos
          have hgeq : Vlim ν T - T * m = ∫ x, max (x - m) 0 ∂ν := by
            have hT0 : T ∈ Set.Icc (0:ℝ) 1 := htstar01
            have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
            have h1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
            have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({T} : Set ℝ) :=
              (Set.countable_singleton T).ae_notMem volume
            rw [hVlim_q, hG m, ← intervalIntegral.integral_add_adjacent_intervals (hqpos m 0 T h0 hT0)
              (hqpos m T 1 hT0 h1)]
            have hA : ∫ s in (0:ℝ)..T, max (q s - m) 0 = ∫ s in (0:ℝ)..T, (q s - m) := by
              apply intervalIntegral.integral_congr_ae
              filter_upwards [hae] with s hs hs'
              rw [Set.uIoc_of_le hT0.1] at hs'
              have hsT : s < T := lt_of_le_of_ne hs'.2 (by simpa using hs)
              exact max_eq_left (sub_nonneg.mpr (hbelow s ⟨hs'.1, hsT⟩))
            have hB : ∫ s in T..(1:ℝ), max (q s - m) 0 = ∫ s in T..(1:ℝ), (0:ℝ) := by
              apply intervalIntegral.integral_congr_ae
              have hae1 : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) :=
                (Set.countable_singleton 1).ae_notMem volume
              filter_upwards [hae1] with s hs hs'
              rw [Set.uIoc_of_le hT0.2] at hs'
              have hs1 : s < 1 := lt_of_le_of_ne hs'.2 (by simpa using hs)
              exact max_eq_right (sub_nonpos.mpr (habove s ⟨hs'.1, hs1⟩))
            rw [hA, hB, intervalIntegral.integral_sub (hqii' 0 T h0 hT0) intervalIntegrable_const]
            simp
          have htp : 0 < T := by
            rcases htstar01.1.eq_or_lt with h | h
            · exfalso; rw [← h] at hgeq; simp [Vlim] at hgeq; linarith
            · exact h
          have hup := hE1 T ⟨htstar01, fun s hs => by simp only [hmc]; exact h2 s hs⟩
          have hlo := hE2 T htp htstar01.2 (by rw [hmc, hgeq]; exact hgpos)
          rw [hmc, hgeq] at hup hlo
          set g := ∫ x, max (x - m) 0 ∂ν with hg
          rw [Metric.tendsto_atTop]
          intro ε hε
          have hev := (hup (ε * g / 2) (by positivity)).and ((hlo (ε * g / 2) (by positivity)).and (eventually_ge_atTop 1))
          obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
          refine ⟨N0, fun N hN => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hN0 N hN
          have hNpos : (0:ℝ) < N := by exact_mod_cast h3
          have hden : 0 < (N:ℝ) * g := mul_pos hNpos hgpos
          rw [Real.dist_eq, abs_lt]
          constructor
          · rw [lt_sub_iff_add_lt, lt_div_iff₀ hden]; nlinarith
          · rw [sub_lt_iff_lt_add, div_lt_iff₀ hden]; nlinarith
