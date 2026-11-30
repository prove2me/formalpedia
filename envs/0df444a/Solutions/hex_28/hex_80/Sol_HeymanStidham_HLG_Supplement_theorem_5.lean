-- Prove2me | solution 1 for HeymanStidham.HLG.Supplement.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:19.898626+00:00
-- url     : https://prove2.me/submissions/50e054f5-df83-4158-a090-ecaf41bc7896

import Mathlib
import Definitions.hex_c5.hex_94.Def_HeymanStidham_HLG_Setting
import Definitions.hex_23.hex_0e.Def_HeymanStidham_HLG_Supplement_Regenerative
import Definitions.hex_35.hex_8e.Def_HeymanStidham_HLG_Supplement_Lift
import Definitions.hex_ac.hex_ed.Def_HeymanStidham_HLG_Supplement_Ensemble

open HeymanStidham
open HeymanStidham.HLG
open HeymanStidham.HLG.Supplement

open MeasureTheory

/-- THEOREM 5, p. 988: the regenerative companion in both inherited domains.
The two sequences may have unrelated regeneration epochs and be dependent.
The inherited finite-limit conditions are not replaced by a reward moment. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (t : Ω → ℕ → ℝ) (f : Ω → ℕ → ℝ → ℝ) (s : Ω → ℕ → ℝ)
    (hpath : ∀ᵐ ω ∂P, InheritedPath (t ω) (f ω) (s ω))
    (hviii : IsRegenerative (fun n ω => interarrival (t ω) n) P)
    (hix : IsRegenerative (fun n ω => custTotal (f ω) n) P) :
    ∃ (lam : ℝ) (G H : Ω → ℝ), 0 < lam ∧
      Integrable G P ∧ Integrable H P ∧
      (∀ᵐ ω ∂P, IsArrivalRate (t ω) lam ∧
        IsCustomerAverage (custTotal (f ω)) (G ω) ∧
        IsTimeAverage (rate (f ω)) (H ω) ∧ H ω = lam * G ω) ∧
      ensembleAverage P H = lam * ensembleAverage P G := by
        open Filter Topology ProbabilityTheory in
        · have hcnt : ∀ (t : ℕ → ℝ), Monotone t → ∀ l : ℝ, 0 < l → IsArrivalRate t l →
              ∀ T n, n < arrivalCount t T ↔ t n ≤ T := by
            intro t ht l hl0 hl T n
            have hfin : ∀ T, {n | t n ≤ T}.Finite := by
              intro T
              obtain ⟨T', h1, h2⟩ := ((hl.eventually (lt_mem_nhds (half_lt_self hl0))).and
                (eventually_ge_atTop (max T 1))).exists
              have hT'pos : 0 < T' := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) h2)
              have hne : arrivalCount t T' ≠ 0 := by
                intro h0
                rw [h0] at h1
                simp at h1
                linarith
              have : {n | t n ≤ T'}.Finite := by
                by_contra hinf
                exact hne (Set.Infinite.ncard hinf)
              exact this.subset (fun n hn => le_trans (Set.mem_setOf.mp hn) (le_trans (le_max_left _ _) h2))
            classical
            set S := (hfin T).toFinset with hS
            have hcard : arrivalCount t T = S.card := Set.ncard_eq_toFinset_card _ (hfin T)
            have hmem : ∀ m, m ∈ S ↔ t m ≤ T := by intro m; simp [hS]
            have hsub : S ⊆ Finset.range S.card := by
              intro m hm
              have : Finset.range (m+1) ⊆ S := by
                intro k hk
                rw [hmem]
                exact le_trans (ht (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) ((hmem m).1 hm)
              have := Finset.card_le_card this
              simp at this
              exact Finset.mem_range.mpr (by omega)
            have heq : S = Finset.range S.card := Finset.eq_of_subset_of_card_le hsub (by simp)
            rw [hcard, ← hmem, heq, Finset.mem_range, ← heq]
          have hrep : ∀ (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ), CondI t f s →
              (∀ T n, n < arrivalCount t T ↔ t n ≤ T) → ∀ T τ, 0 ≤ τ → τ ≤ T →
              rate f τ = ∑ n ∈ Finset.range (arrivalCount t T), f n τ := by
            intro t f s hI hN T τ hτ hτT
            unfold rate
            apply tsum_eq_sum
            intro n hn
            rw [Finset.mem_range, hN] at hn
            apply hI.2 n τ hτ
            intro h
            exact hn (le_trans h.1 hτT)
          have hNmono : ∀ (t : ℕ → ℝ), (∀ T n, n < arrivalCount t T ↔ t n ≤ T) →
              Monotone (arrivalCount t) := by
            intro t hN T T' hTT'
            by_contra h
            push_neg at h
            have h1 := (hN T _).1 h
            have h2 := (hN T' (arrivalCount t T')).2 (le_trans h1 hTT')
            omega
          have hNtop : ∀ (t : ℕ → ℝ), (∀ T n, n < arrivalCount t T ↔ t n ≤ T) →
              Tendsto (arrivalCount t) atTop atTop := by
            intro t hN
            refine tendsto_atTop_atTop.2 fun b => ⟨t b, fun x hx => ?_⟩
            have := (hN x b).2 hx
            omega
          -- the U-part limit
          have hUlim : ∀ (t : ℕ → ℝ) (a : ℕ → ℝ) (l G c : ℝ), 0 < c →
              (∀ T n, n < arrivalCount t T ↔ t n ≤ T) → IsArrivalRate t l → IsCustomerAverage a G →
              Tendsto (fun T => (∑ n ∈ Finset.range (arrivalCount t (T / c)), a n) / T) atTop
                (𝓝 (l * G / c)) := by
            intro t a l G c hc hN hl hG
            have hTc : Tendsto (fun T : ℝ => T / c) atTop atTop := tendsto_id.atTop_div_const hc
            have h1 : Tendsto (fun T : ℝ => (∑ n ∈ Finset.range (arrivalCount t (T / c)), a n) /
                (arrivalCount t (T / c) : ℝ)) atTop (𝓝 G) := (hG.comp (hNtop t hN)).comp hTc
            have h2 : Tendsto (fun T : ℝ => (arrivalCount t (T / c) : ℝ) / (T / c)) atTop (𝓝 l) :=
              hl.comp hTc
            have h3 := (h1.mul h2).div_const c
            rw [show G * l / c = l * G / c by ring] at h3
            refine h3.congr' ?_
            have hev1 : ∀ᶠ T : ℝ in atTop, 1 ≤ arrivalCount t (T / c) :=
              hTc.eventually (tendsto_atTop.1 (hNtop t hN) 1)
            filter_upwards [hev1, eventually_gt_atTop 0] with T hT1 hT0
            have : (arrivalCount t (T / c) : ℝ) ≠ 0 := by
              have : (1:ℝ) ≤ arrivalCount t (T / c) := by exact_mod_cast hT1
              linarith
            field_simp
          have hint1 : ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Ici 0) → ∀ T, 0 ≤ T →
              IntervalIntegrable g volume 0 T := by
            intro g hg T hT
            rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
            exact hg.mono_set (fun x hx => le_of_lt hx.1)
          have hle1 : ∀ (g : ℝ → ℝ), IntegrableOn g (Set.Ici 0) → (∀ τ, 0 ≤ τ → 0 ≤ g τ) →
              ∀ T, 0 ≤ T → ∫ τ in (0:ℝ)..T, g τ ≤ ∫ τ in Set.Ici (0:ℝ), g τ := by
            intro g hg hpos T hT
            rw [intervalIntegral.integral_of_le hT]
            apply setIntegral_mono_set hg
            · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using hpos x hx
            · exact Eventually.of_forall (fun x hx => le_of_lt hx.1)
          have heq1 : ∀ (g : ℝ → ℝ) (a : ℝ), IntegrableOn g (Set.Ici 0) → (∀ τ, 0 ≤ τ → a < τ → g τ = 0) →
              ∀ T, 0 ≤ T → a ≤ T → ∫ τ in (0:ℝ)..T, g τ = ∫ τ in Set.Ici (0:ℝ), g τ := by
            intro g a hg hz T hT haT
            rw [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
            symm
            apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ici
              (fun x hx => hx.1)
            intro x hx
            apply hz x hx.1
            by_contra h
            exact hx.2 ⟨hx.1, le_trans (not_lt.1 h) haT⟩
          have hNN : ∀ (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ), Monotone t → 0 ≤ t 0 →
              CondI t f s → CondII s → (∀ n, IntegrableOn (f n) (Set.Ici 0)) →
              (∀ n τ, 0 ≤ τ → 0 ≤ f n τ) → ∀ l, 0 < l → IsArrivalRate t l →
              ∀ G, IsCustomerAverage (custTotal f) G → IsTimeAverage (rate f) (l * G) := by
            intro t f s ht ht0 hI hII hint hpos l hl hlr G hG
            have hN := hcnt t ht l hl hlr
            have htn : ∀ n, 0 ≤ t n := fun n => le_trans ht0 (ht (Nat.zero_le n))
            have hEq : ∀ T, 0 ≤ T → Set.EqOn (rate f)
                (fun τ => ∑ n ∈ Finset.range (arrivalCount t T), f n τ) (Set.uIcc 0 T) := by
              intro T hT τ hτ
              rw [Set.uIcc_of_le hT] at hτ
              exact hrep t f s hI hN T τ hτ.1 hτ.2
            have hII' : ∀ T, 0 ≤ T → IntervalIntegrable (rate f) volume 0 T := by
              intro T hT
              have h1 : IntervalIntegrable (fun τ => ∑ n ∈ Finset.range (arrivalCount t T), f n τ)
                  volume 0 T := by
                have := IntervalIntegrable.sum (Finset.range (arrivalCount t T))
                  (fun n _ => hint1 _ (hint n) T hT)
                refine this.congr ?_
                intro τ _
                simp [Finset.sum_apply]
              rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at h1 ⊢
              refine h1.congr_fun ?_ measurableSet_Ioc
              intro τ hτ
              exact (hEq T hT (by rw [Set.uIcc_of_le hT]; exact ⟨le_of_lt hτ.1, hτ.2⟩)).symm
            have hI' : ∀ T, 0 ≤ T → ∫ τ in (0:ℝ)..T, rate f τ =
                ∑ n ∈ Finset.range (arrivalCount t T), ∫ τ in (0:ℝ)..T, f n τ := by
              intro T hT
              rw [intervalIntegral.integral_congr (hEq T hT)]
              apply intervalIntegral.integral_finset_sum
              intro n _
              exact hint1 _ (hint n) T hT
            have hfz : ∀ n τ, 0 ≤ τ → t n + s n < τ → f n τ = 0 := by
              intro n τ hτ h
              apply hI.2 n τ hτ
              intro h'
              linarith [h'.2]
            have hup : ∀ T, 0 ≤ T → ∫ τ in (0:ℝ)..T, rate f τ ≤
                ∑ n ∈ Finset.range (arrivalCount t T), custTotal f n := by
              intro T hT
              rw [hI' T hT]
              apply Finset.sum_le_sum
              intro n _
              exact hle1 _ (hint n) (hpos n) T hT
            have hnn : ∀ T, 0 ≤ T → 0 ≤ ∫ τ in (0:ℝ)..T, rate f τ := by
              intro T hT
              rw [hI' T hT]
              apply Finset.sum_nonneg
              intro n _
              exact intervalIntegral.integral_nonneg hT (fun τ hτ => hpos n τ hτ.1)
            -- growth of t
            have hgrow : ∃ n1 : ℕ, ∀ n : ℕ, n1 ≤ n → ((n:ℝ) + 1) ≤ 2 * l * t n := by
              obtain ⟨T0, hT0⟩ := eventually_atTop.1 ((hlr.eventually (gt_mem_nhds
                (show l < 2 * l by linarith))).and (eventually_gt_atTop (0:ℝ)))
              refine ⟨arrivalCount t (T0 + 1), fun n hn => ?_⟩
              have h1 : T0 + 1 < t n := by
                by_contra h
                have := (hN (T0+1) n).2 (not_lt.1 h)
                omega
              obtain ⟨h2, h3⟩ := hT0 (t n) (by linarith)
              have h4 : n < arrivalCount t (t n) := (hN _ n).2 le_rfl
              have h5 : ((n:ℝ) + 1) ≤ arrivalCount t (t n) := by exact_mod_cast h4
              rw [div_lt_iff₀ h3] at h2
              linarith
            have hsmall : ∀ ε, 0 < ε → ∃ n0, ∀ n, n0 ≤ n → s n ≤ ε * t n := by
              intro ε hε
              obtain ⟨n1, hn1⟩ := hgrow
              obtain ⟨n2, hn2⟩ := eventually_atTop.1 (hII.eventually (gt_mem_nhds
                (show (0:ℝ) < ε / (2 * l) by positivity)))
              refine ⟨max n1 n2, fun n hn => ?_⟩
              have a1 := hn1 n (le_trans (le_max_left _ _) hn)
              have a2 := hn2 n (le_trans (le_max_right _ _) hn)
              have hp : (0:ℝ) < (n:ℝ) + 1 := by positivity
              rw [div_lt_div_iff₀ hp (by positivity)] at a2
              nlinarith
            have hG0 : 0 ≤ G := by
              apply ge_of_tendsto' hG
              intro N
              apply div_nonneg _ (Nat.cast_nonneg _)
              apply Finset.sum_nonneg
              intro n _
              exact setIntegral_nonneg measurableSet_Ici (fun τ hτ => hpos n τ hτ)
            refine ⟨hII', ?_⟩
            have hU1 := hUlim t (custTotal f) l G 1 one_pos hN hlr hG
            simp only [div_one] at hU1
            rw [tendsto_order]
            constructor
            · intro a ha
              by_cases ha0 : a < 0
              · filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
                exact lt_of_lt_of_le ha0 (div_nonneg (hnn T hT.le) hT.le)
              push_neg at ha0
              set ε := (l * G - a) / (a + 1) with hεdef
              have hε : 0 < ε := div_pos (by linarith) (by linarith)
              have hεa : a < l * G / (1 + ε) := by
                rw [lt_div_iff₀ (by linarith)]
                have : a * ε < l * G - a := by
                  rw [hεdef, mul_div_assoc']
                  rw [div_lt_iff₀ (by linarith)]
                  nlinarith
                nlinarith
              obtain ⟨n0, hn0⟩ := hsmall ε hε
              have hL := (hUlim t (custTotal f) l G (1 + ε) (by linarith) hN hlr hG).sub
                ((tendsto_const_nhds (x := ∑ n ∈ Finset.range n0, custTotal f n)).div_atTop tendsto_id)
              rw [sub_zero] at hL
              have hev := hL.eventually (lt_mem_nhds hεa)
              have hTc : Tendsto (fun T : ℝ => T / (1 + ε)) atTop atTop :=
                tendsto_id.atTop_div_const (by linarith)
              have hev2 : ∀ᶠ T : ℝ in atTop, n0 ≤ arrivalCount t (T / (1 + ε)) :=
                hTc.eventually (tendsto_atTop.1 (hNtop t hN) n0)
              filter_upwards [hev, hev2, eventually_gt_atTop (0:ℝ)] with T h1 h2 hT
              refine lt_of_lt_of_le h1 ?_
              simp only [id]
              rw [← sub_div]
              apply div_le_div_of_nonneg_right _ hT.le
              rw [← Finset.sum_Ico_eq_sub _ h2, hI' T hT.le]
              have hsub : Finset.Ico n0 (arrivalCount t (T / (1 + ε))) ⊆
                  Finset.range (arrivalCount t T) := by
                intro n hn
                rw [Finset.mem_Ico] at hn
                rw [Finset.mem_range]
                exact lt_of_lt_of_le hn.2 (hNmono t hN (div_le_self hT.le (by linarith)))
              calc ∑ n ∈ Finset.Ico n0 (arrivalCount t (T / (1 + ε))), custTotal f n
                  = ∑ n ∈ Finset.Ico n0 (arrivalCount t (T / (1 + ε))), ∫ τ in (0:ℝ)..T, f n τ := by
                    apply Finset.sum_congr rfl
                    intro n hn
                    rw [Finset.mem_Ico] at hn
                    have h3 := (hN _ n).1 hn.2
                    rw [le_div_iff₀ (by linarith)] at h3
                    have h4 := hn0 n hn.1
                    have h5 := htn n
                    symm
                    apply heq1 _ (t n + s n) (hint n) (fun τ hτ h => hfz n τ hτ h) T hT.le
                    nlinarith
                _ ≤ ∑ n ∈ Finset.range (arrivalCount t T), ∫ τ in (0:ℝ)..T, f n τ := by
                    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
                    intro n _ _
                    exact intervalIntegral.integral_nonneg hT.le (fun τ hτ => hpos n τ hτ.1)
            · intro b hb
              filter_upwards [hU1.eventually (gt_mem_nhds hb), eventually_gt_atTop (0:ℝ)] with T h1 hT
              exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hup T hT.le) hT.le) h1
          have hA : ∀ (t : ℕ → ℝ) (f : ℕ → ℝ → ℝ) (s : ℕ → ℝ), InheritedPath t f s →
              ∃ l G H : ℝ, 0 < l ∧ IsArrivalRate t l ∧ IsCustomerAverage (custTotal f) G ∧
                IsTimeAverage (rate f) H ∧ H = l * G := by
            intro t f s ⟨ht, ht0, hI, hII, hint, ⟨l, hl, hlr⟩, hcase⟩
            rcases hcase with ⟨hpos, G, hG⟩ | ⟨Gp, Gm, hGp, hGm⟩
            · exact ⟨l, G, l * G, hl, hlr, hG, hNN t f s ht ht0 hI hII hint hpos l hl hlr G hG, rfl⟩
            have hN := hcnt t ht l hl hlr
            have hIp : CondI t (posPartFn f) s := ⟨hI.1, fun n τ hτ h => by
              simp [posPartFn, hI.2 n τ hτ h]⟩
            have hIm : CondI t (negPartFn f) s := ⟨hI.1, fun n τ hτ h => by
              simp [negPartFn, hI.2 n τ hτ h]⟩
            have hintp : ∀ n, IntegrableOn (posPartFn f n) (Set.Ici 0) := fun n => by
              have := (hint n).pos_part
              refine this.congr (Eventually.of_forall fun τ => ?_)
              simp [posPartFn, max_comm]
            have hintm : ∀ n, IntegrableOn (negPartFn f n) (Set.Ici 0) := fun n => by
              have := (hint n).neg_part
              refine this.congr (Eventually.of_forall fun τ => ?_)
              simp [negPartFn, max_comm]
            have hP := hNN t _ s ht ht0 hIp hII hintp (fun n τ _ => le_max_left _ _) l hl hlr Gp hGp
            have hM := hNN t _ s ht ht0 hIm hII hintm (fun n τ _ => le_max_left _ _) l hl hlr Gm hGm
            have hct : ∀ n, custTotal f n = custTotal (posPartFn f) n - custTotal (negPartFn f) n := by
              intro n
              unfold custTotal
              rw [← integral_sub (hintp n) (hintm n)]
              congr 1
              ext τ
              simp only [posPartFn, negPartFn]
              rcases le_total 0 (f n τ) with h | h
              · rw [max_eq_right h, max_eq_left (by linarith)]; ring
              · rw [max_eq_left h, max_eq_right (by linarith)]; ring
            have hrt : ∀ τ, 0 ≤ τ → rate f τ = rate (posPartFn f) τ - rate (negPartFn f) τ := by
              intro τ hτ
              rw [hrep t f s hI hN τ τ hτ le_rfl, hrep t _ s hIp hN τ τ hτ le_rfl,
                hrep t _ s hIm hN τ τ hτ le_rfl, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl
              intro n _
              simp only [posPartFn, negPartFn]
              rcases le_total 0 (f n τ) with h | h
              · rw [max_eq_right h, max_eq_left (by linarith)]; ring
              · rw [max_eq_left h, max_eq_right (by linarith)]; ring
            refine ⟨l, Gp - Gm, l * Gp - l * Gm, hl, hlr, ?_, ?_, by ring⟩
            · have := hGp.sub hGm
              refine this.congr (fun N => ?_)
              rw [← sub_div, ← Finset.sum_sub_distrib]
              simp only [hct]
            · have hEq : ∀ T, 0 ≤ T → Set.EqOn (rate f)
                  (fun τ => rate (posPartFn f) τ - rate (negPartFn f) τ) (Set.uIcc 0 T) := by
                intro T hT τ hτ
                rw [Set.uIcc_of_le hT] at hτ
                exact hrt τ hτ.1
              refine ⟨fun T hT => ?_, ?_⟩
              · have h1 := (hP.1 T hT).sub (hM.1 T hT)
                rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT] at h1 ⊢
                refine h1.congr_fun ?_ measurableSet_Ioc
                intro τ hτ
                exact (hrt τ (le_of_lt hτ.1)).symm
              · refine (hP.2.sub hM.2).congr' ?_
                filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
                rw [← sub_div, ← intervalIntegral.integral_sub (hP.1 T hT) (hM.1 T hT),
                  intervalIntegral.integral_congr (hEq T hT)]
          -- B: the arrival rate is a.s. constant
          have hconst : ∀ (h : Ω → ℝ), Measurable h →
              (∀ q : ℝ, P {ω | h ω ≤ q} = 0 ∨ P {ω | h ω ≤ q} = 1) → ∃ c, ∀ᵐ ω ∂P, h ω = c := by
            intro h hm h01
            have hAB : ∀ q : ℝ, (∀ᵐ ω ∂P, h ω ≤ q) ∨ (∀ᵐ ω ∂P, q < h ω) := by
              intro q
              have hms : MeasurableSet {ω | h ω ≤ q} := measurableSet_le hm measurable_const
              rcases h01 q with h0 | h1
              · right
                rw [ae_iff]
                simpa using h0
              · left
                rw [ae_iff]
                have := (prob_compl_eq_zero_iff hms).2 h1
                simpa [Set.compl_setOf] using this
            have hne : ∃ q, ∀ᵐ ω ∂P, h ω ≤ q := by
              by_contra hcon
              have hcon : ∀ q : ℝ, ¬ ∀ᵐ ω ∂P, h ω ≤ q := fun q hq => hcon ⟨q, hq⟩
              have : ∀ᵐ ω ∂P, ∀ n : ℕ, (n:ℝ) < h ω :=
                ae_all_iff.2 (fun n => (hAB n).resolve_left (hcon n))
              obtain ⟨ω, hω⟩ := this.exists
              obtain ⟨n, hn⟩ := exists_nat_gt (h ω)
              linarith [hω n]
            have hlb : ∃ q0, ∀ᵐ ω ∂P, q0 < h ω := by
              by_contra hcon
              have hcon : ∀ q : ℝ, ¬ ∀ᵐ ω ∂P, q < h ω := fun q hq => hcon ⟨q, hq⟩
              have : ∀ᵐ ω ∂P, ∀ n : ℕ, h ω ≤ -(n:ℝ) :=
                ae_all_iff.2 (fun n => (hAB _).resolve_right (hcon _))
              obtain ⟨ω, hω⟩ := this.exists
              obtain ⟨n, hn⟩ := exists_nat_gt (-h ω)
              linarith [hω n]
            obtain ⟨q0, hq0⟩ := hlb
            set S := {q : ℝ | ∀ᵐ ω ∂P, h ω ≤ q} with hS
            have hbdd : BddBelow S := ⟨q0, fun q hq => by
              obtain ⟨ω, h1, h2⟩ := ((show ∀ᵐ ω ∂P, h ω ≤ q from hq).and hq0).exists
              linarith⟩
            have hSne : S.Nonempty := hne
            refine ⟨sInf S, ?_⟩
            have hup : ∀ n : ℕ, ∀ᵐ ω ∂P, h ω ≤ sInf S + 1/((n:ℝ)+1) := by
              intro n
              have hp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
              obtain ⟨q, hq, hlt⟩ := exists_lt_of_csInf_lt hSne
                (show sInf S < sInf S + 1/((n:ℝ)+1) by linarith)
              filter_upwards [show ∀ᵐ ω ∂P, h ω ≤ q from hq] with ω hω
              linarith
            have hdn : ∀ n : ℕ, ∀ᵐ ω ∂P, sInf S - 1/((n:ℝ)+1) < h ω := by
              intro n
              refine (hAB _).resolve_left (fun hin => ?_)
              have := csInf_le hbdd hin
              have : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
              linarith
            filter_upwards [ae_all_iff.2 hup, ae_all_iff.2 hdn] with ω h1 h2
            apply le_antisymm
            · apply le_of_forall_pos_lt_add
              intro ε hε
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
              linarith [h1 n]
            · apply le_of_forall_pos_lt_add
              intro ε hε
              obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
              linarith [h2 n]
          have hZ : ∀ X : ℕ → Ω → ℝ, IsRegenerative X P →
              (∀ᵐ ω ∂P, ∃ G, IsCustomerAverage (fun n => X n ω) G) →
              ∃ c, ∀ᵐ ω ∂P, IsCustomerAverage (fun n => X n ω) c := by
            intro X hX hconv
            obtain ⟨hXm, R, hRm, hRmono, hDm, hCm, hind, hident, hint⟩ := hX
            set Z : ℕ → Ω → ℕ × (ℕ → ℝ) := fun k => if k = 0 then delayBlock X R
              else cycleBlock X R (k - 1) with hZdef
            set sg : ℕ → MeasurableSpace Ω := fun k => MeasurableSpace.comap (Z k) inferInstance
              with hsdef
            have hiI : iIndep sg P := hind.iIndep
            have hle : ∀ k, sg k ≤ ‹MeasurableSpace Ω› := by
              intro k
              apply Measurable.comap_le
              by_cases hk : k = 0
              · simp only [hZdef, hk, if_true]; exact hDm
              · simp only [hZdef, hk, if_false]; exact hCm _
            set len : ℕ × (ℕ → ℝ) → ℝ := fun z => (z.1 : ℝ) with hlendef
            set sm : ℕ × (ℕ → ℝ) → ℝ := fun z => ∑ j ∈ Finset.range z.1, z.2 j with hsmdef
            have hlen : Measurable len := (measurable_of_countable _).comp measurable_fst
            have hsm : Measurable sm := by
              apply measurable_from_prod_countable_right
              intro n
              show Measurable fun y : ℕ → ℝ => ∑ j ∈ Finset.range n, y j
              exact Finset.measurable_sum _ (fun j _ => measurable_pi_apply j)
            set σ : ℕ → MeasurableSpace Ω := fun M => ⨆ i, ⨆ (_ : i ≥ M), sg i with hσdef
            set ratio : ℕ → ℕ → Ω → ℝ := fun m k ω =>
              (∑ i ∈ Finset.Ico m k, sm (Z (i+1) ω)) / (∑ i ∈ Finset.Ico m k, len (Z (i+1) ω))
              with hratiodef
            set g : ℕ → Ω → ℝ := fun m ω => limsup (fun k => ratio m k ω) atTop with hgdef
            set hf : Ω → ℝ := fun ω => limsup (fun m => g m ω) atTop with hfdef
            have hmeasZ : ∀ M i, M ≤ i → Measurable[σ M] (Z i) := fun M i hi =>
              (comap_measurable (Z i)).mono
                (le_iSup₂ (f := fun i (_ : i ≥ M) => sg i) i hi) le_rfl
            have hmeasR : ∀ M m k, M ≤ m → Measurable[σ M] (ratio m k) := by
              intro M m k hm
              apply Measurable.div
              · exact Finset.measurable_sum _ (fun i hi => hsm.comp (hmeasZ M (i+1)
                  (by simp only [Finset.mem_Ico] at hi; omega)))
              · exact Finset.measurable_sum _ (fun i hi => hlen.comp (hmeasZ M (i+1)
                  (by simp only [Finset.mem_Ico] at hi; omega)))
            have hmeasF : ∀ M, Measurable[σ M] hf := by
              intro M
              have : hf = fun ω => limsup (fun m => g (m + M) ω) atTop := by
                funext ω; exact (Filter.limsup_nat_add (fun m => g m ω) M).symm
              rw [this]
              exact Measurable.limsup (fun m => Measurable.limsup
                (fun k => hmeasR M (m+M) k (by omega)))
            have htail : ∀ q : ℝ, MeasurableSet[limsup sg atTop] {ω | hf ω ≤ q} := by
              intro q
              rw [limsup_eq_iInf_iSup_of_nat, MeasurableSpace.measurableSet_iInf]
              intro M
              exact hmeasF M measurableSet_Iic
            have h01 : ∀ q, P {ω | hf ω ≤ q} = 0 ∨ P {ω | hf ω ≤ q} = 1 := fun q =>
              measure_zero_or_one_of_measurableSet_limsup_atTop hle hiI (htail q)
            have hσ0 : σ 0 ≤ ‹MeasurableSpace Ω› := iSup₂_le (fun i _ => hle i)
            have hfm : Measurable hf := (hmeasF 0).mono hσ0 le_rfl
            obtain ⟨c, hc⟩ := hconst hf hfm h01
            refine ⟨c, ?_⟩
            filter_upwards [hc, hRmono, hconv] with ω hcω hRω hGω
            obtain ⟨G, hG⟩ := hGω
            have key : ∀ m, Tendsto (fun k => ratio m k ω) atTop (𝓝 G) := by
              intro m
              set r : ℕ → ℕ := fun k => R k ω with hrdef
              set S : ℕ → ℝ := fun n => ∑ j ∈ Finset.range n, X j ω with hSdef
              have hblk : ∀ i, Z (i+1) ω = cycleBlock X R i ω := by
                intro i; simp [hZdef]
              have hle' : ∀ i, r i ≤ r (i+1) := fun i => (hRω (Nat.lt_succ_self i)).le
              have hsm_i : ∀ i, sm (Z (i+1) ω) = S (r (i+1)) - S (r i) := by
                intro i
                rw [hblk]
                simp only [hsmdef, cycleBlock, hSdef, hrdef]
                rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.1 hj))]
                have := Finset.sum_range_add_sub_sum_range (fun j => X j ω) (R i ω) (R (i+1) ω - R i ω)
                rw [Nat.add_sub_cancel' (show R i ω ≤ R (i+1) ω from hle' i)] at this
                rw [← this]
              have hlen_i : ∀ i, len (Z (i+1) ω) = (r (i+1) : ℝ) - r i := by
                intro i; rw [hblk]; simp only [hlendef, cycleBlock, hrdef]
                rw [Nat.cast_sub (hle' i)]
              have hratio : ∀ k, m < k → ratio m k ω = (S (r k) - S (r m)) / ((r k : ℝ) - r m) := by
                intro k hk
                simp only [hratiodef, hsm_i, hlen_i]
                rw [Finset.sum_Ico_eq_sub _ hk.le, Finset.sum_Ico_eq_sub _ hk.le,
                  Finset.sum_range_sub (fun i => S (r i)), Finset.sum_range_sub (fun i => S (r i)),
                  Finset.sum_range_sub (fun i => (r i : ℝ)), Finset.sum_range_sub (fun i => (r i : ℝ))]
                ring_nf
              have hr : Tendsto r atTop atTop := hRω.tendsto_atTop
              have hrR : Tendsto (fun k => (r k : ℝ)) atTop atTop :=
                tendsto_natCast_atTop_atTop.comp hr
              have h1 : Tendsto (fun k => S (r k) / r k) atTop (𝓝 G) := hG.comp hr
              have h2 : Tendsto (fun k => (S (r k) / r k - S (r m) / r k) / (1 - (r m : ℝ) / r k))
                  atTop (𝓝 ((G - 0) / (1 - 0))) :=
                Tendsto.div (h1.sub (tendsto_const_nhds.div_atTop hrR))
                  (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hrR)) (by norm_num)
              rw [sub_zero, sub_zero, div_one] at h2
              refine h2.congr' ?_
              filter_upwards [eventually_gt_atTop m] with k hk
              rw [hratio k hk]
              have hrk : (r m : ℝ) < r k := by exact_mod_cast hRω hk
              have hr0 : (0:ℝ) < r k := by linarith [(Nat.cast_nonneg (r m) : (0:ℝ) ≤ r m)]
              have hne : (r k : ℝ) - r m ≠ 0 := by linarith
              field_simp
            have : hf ω = G := by
              simp only [hfdef, hgdef]
              rw [show (fun m => limsup (fun k => ratio m k ω) atTop) = fun _ => G from
                funext fun m => (key m).limsup_eq]
              exact limsup_const G
            rw [← hcω, this]; exact hG
          have hinter : ∀ (t : ℕ → ℝ), Monotone t → ∀ l, 0 < l → IsArrivalRate t l →
              IsCustomerAverage (fun n => interarrival t n) l⁻¹ := by
            intro t ht l hl hlr
            have hN := hcnt t ht l hl hlr
            have hsum : ∀ N, ∑ n ∈ Finset.range (N+1), interarrival t n = t N := by
              intro N
              induction N with
              | zero => simp [interarrival]
              | succ N ih => rw [Finset.sum_range_succ, ih]; simp [interarrival]
            have htop : Tendsto t atTop atTop := by
              refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨arrivalCount t b, fun n hn => ?_⟩
              by_contra h
              push_neg at h
              have := (hN b n).2 h.le
              omega
            have htop1 : Tendsto (fun n => t n - 1) atTop atTop := by
              simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-1) htop
            have hmain : Tendsto (fun n : ℕ => ((n:ℝ)+1) / t n) atTop (𝓝 l) := by
              have hup : Tendsto (fun n => (arrivalCount t (t n) : ℝ) / t n) atTop (𝓝 l) :=
                hlr.comp htop
              have hq : Tendsto (fun n => (t n - 1) / t n) atTop (𝓝 1) := by
                have : Tendsto (fun n => 1 - 1 / t n) atTop (𝓝 (1 - 0)) :=
                  tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop htop)
                rw [sub_zero] at this
                refine this.congr' ?_
                filter_upwards [htop.eventually_gt_atTop 0] with n hn
                field_simp
              have hdn : Tendsto (fun n => (arrivalCount t (t n - 1) : ℝ) / (t n - 1) *
                  ((t n - 1) / t n)) atTop (𝓝 (l * 1)) :=
                Tendsto.mul (hlr.comp htop1) hq
              rw [mul_one] at hdn
              apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hdn hup
              · filter_upwards [htop.eventually_gt_atTop 1] with n hn
                have hc : arrivalCount t (t n - 1) ≤ n := by
                  by_contra h
                  push_neg at h
                  have := (hN _ n).1 h
                  linarith
                have h' : (arrivalCount t (t n - 1) : ℝ) ≤ n := by exact_mod_cast hc
                have e : (arrivalCount t (t n - 1) : ℝ) / (t n - 1) * ((t n - 1) / t n) =
                    (arrivalCount t (t n - 1) : ℝ) / t n := by
                  have : t n - 1 ≠ 0 := by linarith
                  field_simp
                rw [e]
                apply div_le_div_of_nonneg_right _ (by linarith)
                linarith
              · filter_upwards [htop.eventually_gt_atTop 0] with n hn
                apply div_le_div_of_nonneg_right _ hn.le
                have : n + 1 ≤ arrivalCount t (t n) := (hN (t n) n).2 le_rfl
                exact_mod_cast this
            have hinv := hmain.inv₀ hl.ne'
            unfold IsCustomerAverage
            rw [← Filter.tendsto_add_atTop_iff_nat 1]
            refine hinv.congr' ?_
            filter_upwards [htop.eventually_gt_atTop 0] with n hn
            rw [hsum n, inv_div]
            push_cast
            ring
          -- B: the arrival rate is a.s. constant
          have hB : ∃ lam : ℝ, ∀ᵐ ω ∂P, IsArrivalRate (t ω) lam := by
            obtain ⟨c, hc⟩ := hZ _ hviii (by
              filter_upwards [hpath] with ω h
              obtain ⟨ht, -, -, -, -, ⟨l, hl, hlr⟩, -⟩ := h
              exact ⟨l⁻¹, hinter _ ht l hl hlr⟩)
            refine ⟨c⁻¹, ?_⟩
            filter_upwards [hpath, hc] with ω h hcω
            obtain ⟨ht, -, -, -, -, ⟨l, hl, hlr⟩, -⟩ := h
            have e : l⁻¹ = c := tendsto_nhds_unique (hinter _ ht l hl hlr) hcω
            rw [← e, inv_inv]
            exact hlr
          -- C: the customer average is a.s. constant
          have hC : ∃ g0 : ℝ, ∀ᵐ ω ∂P, IsCustomerAverage (custTotal (f ω)) g0 := by
            obtain ⟨c, hc⟩ := hZ _ hix (by
              filter_upwards [hpath] with ω h
              obtain ⟨l, G, H, -, -, hG, -⟩ := hA _ _ _ h
              exact ⟨G, hG⟩)
            exact ⟨c, hc⟩
          obtain ⟨lam, hlam⟩ := hB
          obtain ⟨g0, hg0⟩ := hC
          have hpos : 0 < lam := by
            obtain ⟨ω, hω1, hω2⟩ := ((hpath.and hlam)).exists
            obtain ⟨l, G, H, hl, hl', -⟩ := hA _ _ _ hω1
            rw [tendsto_nhds_unique hl' hω2] at hl
            exact hl
          refine ⟨lam, fun _ => g0, fun _ => lam * g0, hpos, integrable_const _, integrable_const _, ?_, ?_⟩
          · filter_upwards [hpath, hlam, hg0] with ω h1 h2 h3
            obtain ⟨l, G, H, hl, hl', hG, hH, hHG⟩ := hA _ _ _ h1
            have e1 : l = lam := tendsto_nhds_unique hl' h2
            have e2 : G = g0 := tendsto_nhds_unique hG h3
            refine ⟨h2, h3, ?_, rfl⟩
            rw [← e1, ← e2, ← hHG]; exact hH
          · simp [ensembleAverage]
