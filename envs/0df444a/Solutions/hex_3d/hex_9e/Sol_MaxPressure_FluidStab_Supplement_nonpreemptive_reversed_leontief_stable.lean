-- Prove2me | solution 1 for MaxPressure.FluidStab.Supplement.nonpreemptive_reversed_leontief_stable
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:57:55.81054+00:00
-- url     : https://prove2.me/submissions/4aa349cf-1e8d-4c4b-9d04-b89546cb35ec

import Mathlib
import Definitions.hex_94.hex_e9.Def_MaxPressure_FluidStab_Supplement_Residuals

open MaxPressure
open MaxPressure.FluidStab
open MaxPressure.FluidStab.Supplement

open MeasureTheory Filter Topology
set_option maxHeartbeats 0

theorem solution
    {I J K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (N : FluidStab.Network I J K) (P : Throughput.Primitives I J Ω)
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (p : Policy I J Ω)
    (hN : N.Standing) (hP : P.Valid (throughputNetwork N) Pr)
    (hrev : ReversedLeontief.IsReversedLeontief (reversedNetwork N))
    (hEAA : EAA N) (hmoment : Assumption3 P Pr)
    (hLP : ∃ x : Fin J → ℝ, ∃ ρ : ℝ, ρ ≤ 1 ∧ LPFeasible N x ρ)
    (hlegal : Admissible N P Pr p true)
    (hMP : MaximumPressurePolicy N Pr p (extremeAllocs N) true) :
    Stable N Pr p true := by
      (
      intro s hs
      obtain ⟨_, hLH⟩ := hlegal s hs
      have hMPs := hMP s hs
      have hGood := hP.2.2.2.2.2.2.2.2
      unfold Throughput.PathwiseStable
      filter_upwards [hLH, hMPs, hGood] with ω hL hM hG
      obtain ⟨hsL, hfin, hepi, hres0, hstartdec, hfinT, hTV, hTlt, hTint, halloc, hpos, hnp, hZB,
        hsnap, hZeq, -, -, -, -, -, h0dec, hdecfin, hfindec, hconst⟩ := hL
      set h := p s ω with hh
      -- basic facts on the network
      have hBnn : ∀ j i, 0 ≤ N.B j i := fun j i => by rcases hN.2.1 j i with h | h <;> simp [h]
      have hBle : ∀ j i, N.B j i ≤ 1 := fun j i => by rcases hN.2.1 j i with h | h <;> simp [h]
      have hAnn : ∀ k j, 0 ≤ N.A k j := fun k j => by rcases hN.1 k j with h | h <;> simp [h]
      have halloc01 : ∀ a ∈ allocSet N, ∀ j, 0 ≤ a j ∧ a j ≤ 1 := by
        intro a ha j
        refine ⟨ha.1 j, ?_⟩
        obtain ⟨k, hk⟩ := hN.2.2.2.2.1 j
        have h1 := ha.2.1 k
        have : N.A k j * a j ≤ ∑ j', N.A k j' * a j' :=
          Finset.single_le_sum (f := fun j' => N.A k j' * a j') (fun j' _ => mul_nonneg (hAnn k j') (ha.1 j')) (Finset.mem_univ j)
        rw [hk] at this; linarith
      set G : ℝ := ∑ i : Fin I, ∑ j : Fin J, |R N i j| with hG_def
      have hRa : ∀ a : Fin J → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) → ∀ i, |(Matrix.mulVec (R N) (a)) i| ≤ G := by
        intro a ha i
        have h1 : |(Matrix.mulVec (R N) a) i| ≤ ∑ j, |R N i j| := by
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul]
          have := ha j
          calc |R N i j| * |a j| ≤ |R N i j| * 1 := by
                apply mul_le_mul_of_nonneg_left _ (abs_nonneg _); rw [abs_of_nonneg this.1]; exact this.2
            _ = _ := mul_one _
        exact h1.trans (Finset.single_le_sum (f := fun i => ∑ j, |R N i j|)
          (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
      have hZnn : ∀ t, 0 ≤ t → ∀ i, 0 ≤ h.Z t i := fun t ht => (hZB t ht).1
      -- last decision
      have hlast : ∀ t, 0 ≤ t → ∃ u ∈ h.decisions, 0 ≤ u ∧ u ≤ t ∧ h.rate t = h.rate u ∧ h.Z t = h.Z u := by
        intro t ht
        have hSfin : (h.decisions ∩ Set.Icc 0 t).Finite := hdecfin t ht
        have h0S : (0:ℝ) ∈ hSfin.toFinset := by simp [h0dec, ht]
        set u := hSfin.toFinset.max' ⟨0, h0S⟩ with hu
        have huS : u ∈ hSfin.toFinset := Finset.max'_mem _ _
        simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_Icc] at huS
        have hmax : ∀ d ∈ h.decisions, 0 ≤ d → d ≤ t → d ≤ u := fun d hd hd0 hdt =>
          Finset.le_max' _ _ (by simp [hd, hd0, hdt])
        refine ⟨u, huS.1, huS.2.1, huS.2.2, ?_, ?_⟩
        · rcases eq_or_lt_of_le huS.2.2 with heq | hlt
          · rw [heq]
          · have hF : (h.decisions ∩ Set.Ioc t (t+1)).Finite :=
              (hdecfin (t+1) (by linarith)).subset (fun d hd => ⟨hd.1, by linarith [hd.2.1], hd.2.2⟩)
            have hnot : t ∉ h.decisions ∩ Set.Ioc t (t+1) := fun hh => lt_irrefl t hh.2.1
            have hopen : (h.decisions ∩ Set.Ioc t (t+1))ᶜ ∈ 𝓝 t :=
              hF.isClosed.isOpen_compl.mem_nhds hnot
            obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
            have hv : t < t + min ε 1 := by have := lt_min hε one_pos; linarith
            have := hconst u (t + min ε 1) huS.2.1 (by linarith) ?_ t ⟨huS.2.2, hv⟩
            · exact this
            · ext d
              simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
              intro ⟨hud, hdv⟩ hd
              by_cases hdt : d ≤ t
              · have := hmax d hd (by linarith) hdt; linarith
              · push_neg at hdt
                apply hball (show d ∈ Metric.ball t ε from ?_) ⟨hd, hdt, by linarith [min_le_right ε 1]⟩
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
                linarith [min_le_left ε 1]
        · funext i
          have hf : ∀ j, finished h j t = finished h j u := by
            intro j
            unfold finished
            congr 1
            ext n
            simp only [Set.mem_setOf_eq]
            constructor
            · rintro ⟨hn, hft⟩
              refine ⟨hn, ?_⟩
              have hne : h.finish j n ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hft
              obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hne
              rw [← hv] at hft ⊢
              have hvt : v ≤ t := WithTop.coe_le_coe.mp hft
              have hv0 : 0 ≤ v := by
                have := (hepi j n hn); have h2 := this.1.trans this.2.1; rw [← hv] at h2
                exact WithTop.coe_le_coe.mp (by simpa using h2)
              exact WithTop.coe_le_coe.mpr (hmax v (hfindec j n v hn hv.symm) hv0 hvt)
            · rintro ⟨hn, hfu⟩
              exact ⟨hn, hfu.trans (WithTop.coe_le_coe.mpr huS.2.2)⟩
          rw [hZeq t i ht, hZeq u i huS.2.1]
          simp only [hf]
      have gen : ∀ (g : ℕ → ℝ) (c : ℝ), Tendsto (fun n : ℕ => g n / n) atTop (𝓝 c) →
          ∀ ε > 0, ∃ K, ∀ n : ℕ, |g n - c * n| ≤ ε * n + K := by
        intro g c hg ε hε
        obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hg) ε hε
        refine ⟨∑ k ∈ Finset.range (N0 + 1), |g k - c * k|, fun n => ?_⟩
        have hK0 : 0 ≤ ∑ k ∈ Finset.range (N0 + 1), |g k - c * k| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        by_cases hn : n ≤ N0
        · have : |g n - c * n| ≤ ∑ k ∈ Finset.range (N0 + 1), |g k - c * k| :=
            Finset.single_le_sum (f := fun k => |g k - c * k|) (fun _ _ => abs_nonneg _)
              (Finset.mem_range.2 (by omega))
          have : (0:ℝ) ≤ ε * n := by positivity
          linarith
        · have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          have h1 := hN0 n (by omega)
          rw [Real.dist_eq] at h1
          have : g n - c * n = n * (g n / n - c) := by field_simp
          rw [this, abs_mul, abs_of_pos hnpos]
          have := mul_le_mul_of_nonneg_left h1.le hnpos.le
          linarith
      have hV : ∀ j, ∀ ε > 0, ∃ K, ∀ n : ℕ,
          |BellWilliams2001.ThresholdPolicy.partialSum (fun l => (delayedPrimitives N P s).eta j l ω) n
            - N.m j * n| ≤ ε * n + K := by
        intro j ε hε
        obtain ⟨K, hK⟩ := gen _ (N.m j) (hG.1 j) ε hε
        have hK0 : 0 ≤ K := by
          have := hK 0; simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add] at this
          exact (abs_nonneg _).trans this
        cases hr : s.residual j with
        | none =>
          refine ⟨K, fun n => ?_⟩
          have : (fun l => (delayedPrimitives N P s).eta j l ω) = fun l => P.eta j l ω := by
            funext l; simp [delayedPrimitives, hr]
          rw [this]; exact hK n
        | some r =>
          have hsum : ∀ n, BellWilliams2001.ThresholdPolicy.partialSum
              (fun l => (delayedPrimitives N P s).eta j l ω) (n+1) =
              r + BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) n := by
            intro n
            induction n with
            | zero => simp [BellWilliams2001.ThresholdPolicy.partialSum, delayedPrimitives, hr]
            | succ n ih =>
              simp only [BellWilliams2001.ThresholdPolicy.partialSum] at ih ⊢
              rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1), ih,
                Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
              simp [delayedPrimitives, hr]; ring
          refine ⟨K + |r| + |N.m j|, fun n => ?_⟩
          rcases n with _ | n
          · simp [BellWilliams2001.ThresholdPolicy.partialSum]; positivity
          · rw [hsum]
            have h1 := abs_le.1 (hK n)
            have := le_abs_self r; have := neg_abs_le r
            have := le_abs_self (N.m j); have := neg_abs_le (N.m j)
            push_cast
            rw [abs_le]; constructor <;> linarith
      set W : ℝ → Fin I → ℝ := fun t i => (s.queue i : ℝ) - (Matrix.mulVec (R N) (h.T t)) i with hW
      have herr : ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → ∀ i, |h.Z t i - W t i| ≤ ε * t + K := by
        have hP0 : ∀ j i i' ω, P.Phi j i i' 0 ω = 0 := hP.2.2.2.2.2.2.1
        have hrate : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.rate t j ∧ h.rate t j ≤ 1 :=
          fun t ht j => halloc01 _ (halloc t ht) j
        have gen : ∀ (g : ℕ → ℝ) (c : ℝ), Tendsto (fun n : ℕ => g n / n) atTop (𝓝 c) →
            ∀ ε > 0, ∃ K, ∀ n : ℕ, |g n - c * n| ≤ ε * n + K := by
          intro g c hg ε hε
          obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hg) ε hε
          refine ⟨∑ k ∈ Finset.range (N0 + 1), |g k - c * k|, fun n => ?_⟩
          have hK0 : 0 ≤ ∑ k ∈ Finset.range (N0 + 1), |g k - c * k| :=
            Finset.sum_nonneg (fun _ _ => abs_nonneg _)
          by_cases hn : n ≤ N0
          · have : |g n - c * n| ≤ ∑ k ∈ Finset.range (N0 + 1), |g k - c * k| :=
              Finset.single_le_sum (f := fun k => |g k - c * k|) (fun _ _ => abs_nonneg _)
                (Finset.mem_range.2 (by omega))
            have : (0:ℝ) ≤ ε * n := by positivity
            linarith
          · have hnpos : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
            have h1 := hN0 n (by omega)
            rw [Real.dist_eq] at h1
            have : g n - c * n = n * (g n / n - c) := by field_simp
            rw [this, abs_mul, abs_of_pos hnpos]
            have := mul_le_mul_of_nonneg_left h1.le hnpos.le
            linarith
        have hV : ∀ j, ∀ ε > 0, ∃ K, ∀ n : ℕ,
            |BellWilliams2001.ThresholdPolicy.partialSum (fun l => (delayedPrimitives N P s).eta j l ω) n
              - N.m j * n| ≤ ε * n + K := by
          intro j ε hε
          obtain ⟨K, hK⟩ := gen _ (N.m j) (hG.1 j) ε hε
          have hK0 : 0 ≤ K := by
            have := hK 0; simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add] at this
            exact (abs_nonneg _).trans this
          cases hr : s.residual j with
          | none =>
            refine ⟨K, fun n => ?_⟩
            have : (fun l => (delayedPrimitives N P s).eta j l ω) = fun l => P.eta j l ω := by
              funext l; simp [delayedPrimitives, hr]
            rw [this]; exact hK n
          | some r =>
            have hsum : ∀ n, BellWilliams2001.ThresholdPolicy.partialSum
                (fun l => (delayedPrimitives N P s).eta j l ω) (n+1) =
                r + BellWilliams2001.ThresholdPolicy.partialSum (fun l => P.eta j l ω) n := by
              intro n
              induction n with
              | zero => simp [BellWilliams2001.ThresholdPolicy.partialSum, delayedPrimitives, hr]
              | succ n ih =>
                simp only [BellWilliams2001.ThresholdPolicy.partialSum] at ih ⊢
                rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1), ih,
                  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
                simp [delayedPrimitives, hr]; ring
            refine ⟨K + |r| + |N.m j|, fun n => ?_⟩
            rcases n with _ | n
            · simp [BellWilliams2001.ThresholdPolicy.partialSum]; positivity
            · rw [hsum]
              have h1 := abs_le.1 (hK n)
              have := le_abs_self r; have := neg_abs_le r
              have := le_abs_self (N.m j); have := neg_abs_le (N.m j)
              push_cast
              rw [abs_le]; constructor <;> linarith
        have hPhi : ∀ j i i', ∀ ε > 0, ∃ K, ∀ n : ℕ,
            |((delayedPrimitives N P s).Phi j i i' n ω : ℝ) - N.P j i i' * n| ≤ ε * n + K := by
          intro j i i' ε hε
          obtain ⟨K, hK⟩ := gen _ (N.P j i i') (hG.2 j i i') ε hε
          have hK0 : 0 ≤ K := by
            have := hK 0; simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add] at this
            exact (abs_nonneg _).trans this
          cases hr : s.residual j with
          | none =>
            refine ⟨K, fun n => ?_⟩
            simpa [delayedPrimitives, hr] using hK n
          | some r =>
            refine ⟨K + 1 + |N.P j i i'|, fun n => ?_⟩
            rcases n with _ | n
            · simp [delayedPrimitives, hr]; positivity
            · have e : ((delayedPrimitives N P s).Phi j i i' (n+1) ω : ℝ) =
                  ((if N.B j i = 1 ∧ s.destination j i = i' then 1 else 0 : ℕ) : ℝ) + (P.Phi j i i' n ω : ℝ) := by
                simp [delayedPrimitives, hr]
              have hind : ((if N.B j i = 1 ∧ s.destination j i = i' then 1 else 0 : ℕ) : ℝ) ≤ 1 := by
                split_ifs <;> simp
              have hind0 : (0:ℝ) ≤ ((if N.B j i = 1 ∧ s.destination j i = i' then 1 else 0 : ℕ) : ℝ) := by
                positivity
              rw [e]
              have h1 := abs_le.1 (hK n)
              have := le_abs_self (N.P j i i'); have := neg_abs_le (N.P j i i')
              push_cast at hind hind0 ⊢
              rw [abs_le]; constructor <;> linarith
        have hPhi0 : ∀ j i i', (delayedPrimitives N P s).Phi j i i' 0 ω = 0 := by
          intro j i i'
          cases hr : s.residual j <;> simp [delayedPrimitives, hr, hP0]
        have hT : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.T t j ∧ h.T t j ≤ t := by
          intro t ht j
          obtain ⟨hint, heq⟩ := (hTint j).2.2 t ht
          rw [heq]
          have hii : IntervalIntegrable (fun u => h.rate u j) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 hint
          constructor
          · exact intervalIntegral.integral_nonneg ht (fun u hu => (hrate u hu.1 j).1)
          · have := intervalIntegral.integral_mono_on ht hii intervalIntegrable_const
              (fun u hu => (hrate u hu.1 j).2)
            simpa using this
        have hfb : ∀ j, ∃ K0, 0 ≤ K0 ∧ ∀ t, 0 ≤ t → N.m j * (finished h j t : ℝ) ≤ 2 * t + 2 * K0 := by
          intro j
          have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
          obtain ⟨K0, hK0⟩ := hV j (N.m j / 2) (by positivity)
          refine ⟨|K0|, abs_nonneg _, fun t ht => ?_⟩
          have h1 := (hTV j t ht).1
          have h2 := abs_le.1 (hK0 (finished h j t))
          have := (hT t ht j).2
          have := le_abs_self K0
          simp only at h1
          linarith
        have hfT : ∀ j, ∀ δ > 0, ∃ K, ∀ t, 0 ≤ t →
            |(finished h j t : ℝ) - FluidStab.μ N j * h.T t j| ≤ δ * t + K := by
          intro j δ hδ
          have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
          obtain ⟨K0, hK0nn, hK0⟩ := hfb j
          obtain ⟨K', hK'⟩ := hV j (δ * N.m j ^ 2 / 2) (by positivity)
          refine ⟨δ * K0 + δ * N.m j / 2 + |K'| / N.m j + 1, fun t ht => ?_⟩
          have h1 := hTV j t ht
          simp only at h1
          have a := abs_le.1 (hK' (finished h j t))
          have b := abs_le.1 (hK' (finished h j t + 1))
          push_cast at b
          have hb := hK0 t ht
          set f : ℝ := (finished h j t : ℝ) with hfdef
          have hεf : δ * N.m j ^ 2 / 2 * f ≤ δ * N.m j * t + δ * N.m j * K0 := by
            have : δ * N.m j ^ 2 / 2 * f = δ * N.m j / 2 * (N.m j * f) := by ring
            rw [this]
            calc δ * N.m j / 2 * (N.m j * f) ≤ δ * N.m j / 2 * (2 * t + 2 * K0) :=
                  mul_le_mul_of_nonneg_left hb (by positivity)
              _ = _ := by ring
          have hK'a := le_abs_self K'
          have key : |N.m j * f - h.T t j| ≤
              N.m j * (δ * K0 + δ * N.m j / 2 + |K'| / N.m j + 1) + δ * N.m j * t := by
            have e : N.m j * (δ * K0 + δ * N.m j / 2 + |K'| / N.m j + 1) =
                δ * N.m j * K0 + δ * N.m j ^ 2 / 2 + |K'| + N.m j := by field_simp
            have hδm2 : 0 ≤ δ * N.m j ^ 2 := by positivity
            rw [e, abs_le]; constructor <;> linarith
          have e2 : f - FluidStab.μ N j * h.T t j = (N.m j * f - h.T t j) / N.m j := by
            unfold FluidStab.μ; field_simp
          rw [e2, abs_div, abs_of_pos hm, div_le_iff₀ hm]
          linarith
        have hPT : ∀ j a b, ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t →
            |((delayedPrimitives N P s).Phi j a b (finished h j t) ω : ℝ) -
              N.P j a b * (FluidStab.μ N j * h.T t j)| ≤ ε * t + K := by
          intro j a b ε hε
          have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
          obtain ⟨K0, hK0nn, hK0⟩ := hfb j
          obtain ⟨K1, hK1⟩ := hPhi j a b (ε * N.m j / 4) (by positivity)
          obtain ⟨K2, hK2⟩ := hfT j (ε / (2 * (|N.P j a b| + 1))) (by positivity)
          refine ⟨ε * K0 / 2 + |K1| + |N.P j a b| * |K2|, fun t ht => ?_⟩
          have h1 := hK1 (finished h j t)
          have h2 := hK2 t ht
          have hb := hK0 t ht
          set f : ℝ := (finished h j t : ℝ) with hfdef
          have hεf : ε * N.m j / 4 * f ≤ ε * t / 2 + ε * K0 / 2 := by
            have : ε * N.m j / 4 * f = ε / 4 * (N.m j * f) := by ring
            rw [this]; have := mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ ε/4); linarith
          have hP2 : |N.P j a b| * (ε / (2 * (|N.P j a b| + 1))) ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith [abs_nonneg (N.P j a b)]
          have hP3 : |N.P j a b| * (ε / (2 * (|N.P j a b| + 1))) * t ≤ ε / 2 * t :=
            mul_le_mul_of_nonneg_right hP2 ht
          have hP4 : |N.P j a b| * K2 ≤ |N.P j a b| * |K2| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)
          have hK1a := le_abs_self K1
          calc _ = |(((delayedPrimitives N P s).Phi j a b (finished h j t) ω : ℝ) - N.P j a b * f) +
                  N.P j a b * (f - FluidStab.μ N j * h.T t j)| := by ring_nf
            _ ≤ |((delayedPrimitives N P s).Phi j a b (finished h j t) ω : ℝ) - N.P j a b * f| +
                  |N.P j a b| * |f - FluidStab.μ N j * h.T t j| := by
                rw [← abs_mul]; exact abs_add_le _ _
            _ ≤ (ε * N.m j / 4 * f + K1) +
                  |N.P j a b| * ((ε / (2 * (|N.P j a b| + 1))) * t + K2) :=
                add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
            _ ≤ _ := by linarith
        have hsumS : ∀ {α : Type} [DecidableEq α] (S : Finset α) (e : α → ℝ → ℝ),
            (∀ x ∈ S, ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e x t| ≤ ε * t + K) →
            ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |∑ x ∈ S, e x t| ≤ ε * t + K := by
          intro α _ S e
          induction S using Finset.induction_on with
          | empty => intro _ ε hε; exact ⟨0, fun t ht => by simp; positivity⟩
          | insert a S ha ih =>
            intro hx ε hε
            obtain ⟨K1, hK1⟩ := hx a (Finset.mem_insert_self _ _) (ε/2) (by positivity)
            obtain ⟨K2, hK2⟩ := ih (fun x hxS => hx x (Finset.mem_insert_of_mem hxS)) (ε/2) (by positivity)
            refine ⟨K1 + K2, fun t ht => ?_⟩
            rw [Finset.sum_insert ha]
            have := abs_add_le (e a t) (∑ x ∈ S, e x t)
            have := hK1 t ht; have := hK2 t ht
            linarith
        have hsub : ∀ (e1 e2 : ℝ → ℝ),
            (∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e1 t| ≤ ε * t + K) →
            (∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e2 t| ≤ ε * t + K) →
            ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |e1 t - e2 t| ≤ ε * t + K := by
          intro e1 e2 h1 h2 ε hε
          obtain ⟨K1, hK1⟩ := h1 (ε/2) (by positivity)
          obtain ⟨K2, hK2⟩ := h2 (ε/2) (by positivity)
          refine ⟨K1 + K2, fun t ht => ?_⟩
          have := abs_sub (e1 t) (e2 t)
          have := hK1 t ht; have := hK2 t ht
          linarith
        have hi : ∀ i : Fin I, ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |h.Z t i - W t i| ≤ ε * t + K := by
          intro i
          have hsm : ∀ ε > 0, ∃ K, ∀ t, 0 ≤ t → |(∑ j, ((∑ i', ((((delayedPrimitives N P s).Phi j i' i.succ
              (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℕ) : ℝ) -
                FluidStab.μ N j * N.B j i' * N.P j i' i.succ * h.T t j)) -
                N.B j i.succ * ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j)))| ≤ ε * t + K := by
            apply hsumS
            intro j _
            apply hsub
            · apply hsumS
              intro i' _ ε hε
              rcases hN.2.1 j i' with hB | hB
              · refine ⟨0, fun t ht => ?_⟩
                have : ¬ (N.B j i' = 1) := by rw [hB]; norm_num
                simp [hB, hPhi0]; positivity
              · obtain ⟨K, hK⟩ := hPT j i' i.succ ε hε
                refine ⟨K, fun t ht => ?_⟩
                have := hK t ht
                simp only [hB, if_true, mul_one]
                convert this using 2; ring
            · intro ε hε
              obtain ⟨K, hK⟩ := hfT j ε hε
              refine ⟨K, fun t ht => ?_⟩
              rcases hN.2.1 j i.succ with hB | hB
              · rw [hB]; simp; linarith [abs_nonneg ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j), hK t ht]
              · rw [hB, one_mul]; exact hK t ht
          intro ε hε
          obtain ⟨K, hK⟩ := hsm ε hε
          refine ⟨K, fun t ht => ?_⟩
          have iden : h.Z t i - W t i = ∑ j, ((∑ i', ((((delayedPrimitives N P s).Phi j i' i.succ
              (finished h j t * if N.B j i' = 1 then 1 else 0) ω : ℕ) : ℝ) -
                FluidStab.μ N j * N.B j i' * N.P j i' i.succ * h.T t j)) -
                N.B j i.succ * ((finished h j t : ℝ) - FluidStab.μ N j * h.T t j)) := by
            rw [hZeq t i ht, hW]
            simp only [Matrix.mulVec, dotProduct, R, Finset.sum_sub_distrib, mul_sub, sub_mul,
              Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm (s := Finset.univ (α := Fin (I+1)))]
            ring_nf
            have e1 : ∑ x, (finished h x t : ℝ) * N.B x i.succ = ∑ x, N.B x i.succ * (finished h x t : ℝ) :=
              Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
            have e2 : ∑ x, FluidStab.μ N x * N.B x i.succ * h.T t x =
                ∑ x, N.B x i.succ * FluidStab.μ N x * h.T t x :=
              Finset.sum_congr rfl (fun _ _ => by ring)
            rw [e1, e2]; ring
          rw [iden]; exact hK t ht
        intro ε hε
        choose K hK using fun i => hi i ε hε
        refine ⟨∑ i, |K i|, fun t ht i => ?_⟩
        have := hK i t ht
        have : K i ≤ ∑ i, |K i| := (le_abs_self _).trans
          (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        linarith
      have hrate01 : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.rate t j ∧ h.rate t j ≤ 1 :=
        fun t ht j => halloc01 _ (halloc t ht) j
      have hII : ∀ j (a b : ℝ), 0 ≤ a → 0 ≤ b → IntervalIntegrable (fun x => h.rate x j) volume a b := by
        intro j a b ha hb
        have h1 : IntegrableOn (fun x => h.rate x j) (Set.Icc 0 (max a b)) volume := ((hTint j).2.2 _ (le_max_of_le_left ha)).1
        apply IntegrableOn.intervalIntegrable
        apply h1.mono_set
        intro x hx
        rcases Set.mem_uIcc.mp hx with hx | hx
        · exact ⟨le_trans ha hx.1, le_trans hx.2 (le_max_right _ _)⟩
        · exact ⟨le_trans hb hx.1, le_trans hx.2 (le_max_left _ _)⟩
      have hTdiff : ∀ u, 0 ≤ u → ∀ v, u ≤ v → ∀ j, h.T v j - h.T u j = ∫ x in u..v, h.rate x j := by
        intro u hu v huv j
        rw [((hTint j).2.2 v (hu.trans huv)).2, ((hTint j).2.2 u hu).2]
        rw [intervalIntegral.integral_interval_sub_left (hII j 0 v le_rfl (hu.trans huv)) (hII j 0 u le_rfl hu)]
      have hTinc : ∀ u, 0 ≤ u → ∀ j, 0 ≤ h.T (u+1) j - h.T u j ∧ h.T (u+1) j - h.T u j ≤ 1 := by
        intro u hu j
        rw [hTdiff u hu (u+1) (by linarith) j]
        constructor
        · apply intervalIntegral.integral_nonneg (by linarith)
          intro x hx; exact (hrate01 x (hu.trans hx.1) j).1
        · have := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
            (show u ≤ u + 1 by linarith) (hII j u (u+1) hu (by linarith)) intervalIntegrable_const
            (fun x hx => (hrate01 x (hu.trans hx.1) j).2)
          simpa using this
      have hTinc' : ∀ u, 0 ≤ u → ∀ v, u ≤ v → v ≤ u + 1 → ∀ j, 0 ≤ h.T v j - h.T u j ∧ h.T v j - h.T u j ≤ 1 := by
        intro u hu v huv hv j
        rw [hTdiff u hu v huv j]
        constructor
        · apply intervalIntegral.integral_nonneg huv
          intro x hx; exact (hrate01 x (hu.trans hx.1) j).1
        · have := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
            huv (hII j u v hu (hu.trans huv)) intervalIntegrable_const
            (fun x hx => (hrate01 x (hu.trans hx.1) j).2)
          simp at this; linarith
      have hWdiff : ∀ u v i, W v i - W u i = -(Matrix.mulVec (R N) (fun j => h.T v j - h.T u j)) i := by
        intro u v i
        simp only [hW, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        ring
      have hWclose : ∀ u, 0 ≤ u → ∀ v, u ≤ v → v ≤ u+1 → ∀ i, |W v i - W u i| ≤ G := by
        intro u hu v huv hv i
        rw [hWdiff u v i, abs_neg]
        exact hRa _ (fun j => hTinc' u hu v huv hv j) i
      have hGnn : 0 ≤ G := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
      have hpressDec : ∀ ε > 0, ∃ D, ∀ u ∈ h.decisions, 0 ≤ u → -(D + ε * u) ≤ pressure N (h.rate u) (h.Z u) := by
        classical
        -- each activity has a unique processor
        choose kOf hkOf hkU using hrev
        have hkOf' : ∀ j, N.A (kOf j) j = 1 := fun j => hkOf j
        have hkU' : ∀ j k, N.A k j = 1 → k = kOf j := fun j k hk => hkU j k hk
        have hA0 : ∀ j k, k ≠ kOf j → N.A k j = 0 := by
          intro j k hk
          rcases hN.1 k j with h0 | h1
          · exact h0
          · exact absurd (hkU' j k h1) hk
        -- the open activities at a decision run at full rate
        have hbef1 : ∀ u, 0 ≤ u → ∀ j ∈ before s h u, h.rate u j = 1 := by
          intro u hu j hj
          simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          obtain ⟨n, hn, hst, hfi⟩ := hj
          apply hnp rfl u j n hu hn _ hfi
          rcases hst with hlt | ⟨rfl, rfl, hsome⟩
          · exact hlt.le
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
            rw [hres0 j r hr]; simp
        -- hybrid of two extreme allocations along a set of processors is extreme
        have hhyb : ∀ a ∈ extremeAllocs N, ∀ c ∈ extremeAllocs N, ∀ S : Set (Fin K),
            (fun j => if kOf j ∈ S then a j else c j) ∈ extremeAllocs N := by
          classical
          have hmixA : ∀ x ∈ allocSet N, ∀ y ∈ allocSet N, ∀ S : Set (Fin K),
              (fun j => if kOf j ∈ S then x j else y j) ∈ allocSet N := by
            intro x hx y hy S
            have hk : ∀ k, (∑ j, N.A k j * (if kOf j ∈ S then x j else y j)) =
                if k ∈ S then ∑ j, N.A k j * x j else ∑ j, N.A k j * y j := by
              intro k
              by_cases hkS : k ∈ S
              · rw [if_pos hkS]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hkj : k = kOf j
                · rw [← hkj, if_pos hkS]
                · rw [hA0 j k hkj, zero_mul, zero_mul]
              · rw [if_neg hkS]
                refine Finset.sum_congr rfl fun j _ => ?_
                by_cases hkj : k = kOf j
                · rw [← hkj, if_neg hkS]
                · rw [hA0 j k hkj, zero_mul, zero_mul]
            refine ⟨fun j => ?_, fun k => ?_, fun k hk' => ?_⟩
            · show 0 ≤ (if kOf j ∈ S then x j else y j)
              split_ifs
              · exact hx.1 j
              · exact hy.1 j
            · show (∑ j, N.A k j * (if kOf j ∈ S then x j else y j)) ≤ 1
              rw [hk k]; split_ifs
              · exact hx.2.1 k
              · exact hy.2.1 k
            · show (∑ j, N.A k j * (if kOf j ∈ S then x j else y j)) = 1
              rw [hk k]; split_ifs
              · exact hx.2.2 k hk'
              · exact hy.2.2 k hk'
          intro a ha c hc S
          rw [extremeAllocs, mem_extremePoints_iff_left] at ha hc ⊢
          refine ⟨hmixA a ha.1 c hc.1 S, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
          obtain ⟨α, β, hα, hβ, hαβ, hxy⟩ := hseg
          have hpt : ∀ j, α * x₁ j + β * x₂ j = if kOf j ∈ S then a j else c j := by
            intro j
            have := congrFun hxy j
            simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
          have h1 : (fun j => if kOf j ∈ S then x₁ j else a j) = a := by
            refine ha.2 _ (hmixA x₁ hx₁ a ha.1 S) _ (hmixA x₂ hx₂ a ha.1 S) ⟨α, β, hα, hβ, hαβ, ?_⟩
            funext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hj : kOf j ∈ S
            · simp only [if_pos hj]; have := hpt j; rw [if_pos hj] at this; exact this
            · simp only [if_neg hj]; rw [← add_mul, hαβ, one_mul]
          have h2 : (fun j => if kOf j ∈ S then c j else x₁ j) = c := by
            refine hc.2 _ (hmixA c hc.1 x₁ hx₁ S) _ (hmixA c hc.1 x₂ hx₂ S) ⟨α, β, hα, hβ, hαβ, ?_⟩
            funext j
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            by_cases hj : kOf j ∈ S
            · simp only [if_pos hj]; rw [← add_mul, hαβ, one_mul]
            · simp only [if_neg hj]; have := hpt j; rw [if_neg hj] at this; exact this
          funext j
          by_cases hj : kOf j ∈ S
          · have := congrFun h1 j; simp only [if_pos hj] at this ⊢; exact this
          · have := congrFun h2 j; simp only [if_neg hj] at this ⊢; exact this
        -- the maximum pressure over extreme allocations is nonnegative (LP + reversed Leontief)
        have hmax0 : ∀ z : Fin I → ℝ, ∀ a ∈ extremeAllocs N,
            (∀ a' ∈ extremeAllocs N, pressure N a' z ≤ pressure N a z) → 0 ≤ pressure N a z := by
          intro z a _ hamax
          obtain ⟨x, ρ, hρ, hR, hsv, hin, hx0⟩ := hLP
          have hxA : x ∈ allocSet N := by
            refine ⟨hx0, fun k => ?_, hin⟩
            by_cases hk : N.inputProc k
            · exact (hin k hk).le
            · exact (hsv k hk).trans hρ
          have hpx : pressure N x z = 0 := by
            simp only [pressure, hR, dotProduct_zero]
          have hcl : IsClosed (allocSet N) := by
            have e : allocSet N = (⋂ j, {a : Fin J → ℝ | 0 ≤ a j}) ∩
                ((⋂ k, {a : Fin J → ℝ | ∑ j, N.A k j * a j ≤ 1}) ∩
                  (⋂ k, {a : Fin J → ℝ | N.inputProc k → ∑ j, N.A k j * a j = 1})) := by
              ext a; simp [allocSet]
            rw [e]
            refine IsClosed.inter (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j))
              (IsClosed.inter (isClosed_iInter fun k => isClosed_le (by fun_prop) continuous_const)
                (isClosed_iInter fun k => ?_))
            by_cases hk : N.inputProc k
            · simp only [hk, true_implies]
              exact isClosed_eq (by fun_prop) continuous_const
            · simp only [hk, false_implies, Set.setOf_true]; exact isClosed_univ
          have hcpt : IsCompact (allocSet N) := by
            apply IsCompact.of_isClosed_subset (isCompact_univ_pi (fun _ : Fin J => isCompact_Icc (a := (0:ℝ)) (b := 1))) hcl
            intro b hb
            simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
            exact fun j => halloc01 b hb j
          have hcvx : Convex ℝ (allocSet N) := by
            intro u hu v hv α β hα hβ hαβ
            refine ⟨fun j => ?_, fun k => ?_, fun k hk => ?_⟩
            · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact add_nonneg (mul_nonneg hα (hu.1 j)) (mul_nonneg hβ (hv.1 j))
            · have e : ∑ j, N.A k j * (α • u + β • v) j = α * ∑ j, N.A k j * u j + β * ∑ j, N.A k j * v j := by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [e]
              have := mul_le_mul_of_nonneg_left (hu.2.1 k) hα
              have := mul_le_mul_of_nonneg_left (hv.2.1 k) hβ
              linarith
            · have e : ∑ j, N.A k j * (α • u + β • v) j = α * ∑ j, N.A k j * u j + β * ∑ j, N.A k j * v j := by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun j _ => by ring
              rw [e, hu.2.2 k hk, hv.2.2 k hk]; linarith
          have hKM := closure_convexHull_extremePoints hcpt hcvx
          set H : Set (Fin J → ℝ) := {y | pressure N y z ≤ pressure N a z} with hH
          have hlin : ∀ y, pressure N y z = ∑ j, y j * ∑ i, z i * R N i j := by
            intro y
            simp only [pressure, dotProduct, Matrix.mulVec, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have hHcl : IsClosed H := by
            have e : H = {y | ∑ j, y j * ∑ i, z i * R N i j ≤ pressure N a z} := by
              ext y; simp only [hH, Set.mem_setOf_eq, hlin]
            rw [e]; exact isClosed_le (by fun_prop) continuous_const
          have hHcv : Convex ℝ H := by
            intro u hu v hv α β hα hβ hαβ
            simp only [hH, Set.mem_setOf_eq, hlin] at hu hv ⊢
            have e : ∑ j, (α • u + β • v) j * ∑ i, z i * R N i j =
                α * ∑ j, u j * ∑ i, z i * R N i j + β * ∑ j, v j * ∑ i, z i * R N i j := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
            rw [e]
            have := mul_le_mul_of_nonneg_left hu hα
            have := mul_le_mul_of_nonneg_left hv hβ
            have e2 : α * (∑ j, a j * ∑ i, z i * R N i j) + β * (∑ j, a j * ∑ i, z i * R N i j) =
                ∑ j, a j * ∑ i, z i * R N i j := by rw [← add_mul, hαβ, one_mul]
            linarith
          have hsub : closure (convexHull ℝ ((allocSet N).extremePoints ℝ)) ⊆ H :=
            closure_minimal (convexHull_min (fun y hy => hamax y hy) hHcv) hHcl
          rw [hKM] at hsub
          have := hsub hxA
          simp only [hH, Set.mem_setOf_eq, hpx] at this
          exact this
        -- sublinear change of Z over one episode
        have hdZ : ∀ δ > 0, ∃ K0, ∀ j n (w v : ℝ), 1 ≤ n → h.start j n = (w : WithTop ℝ) → 0 ≤ w → w ≤ v →
            (v : WithTop ℝ) < h.finish j n → ∀ i, |h.Z v i - h.Z w i| ≤ δ * v + K0 := by
          intro δ hδ
          have hper : ∀ δ₁ > 0, ∀ j, ∃ K₁, ∀ n (w v : ℝ), 1 ≤ n → h.start j n = (w : WithTop ℝ) → 0 ≤ w → w ≤ v →
              (v : WithTop ℝ) < h.finish j n → v - w ≤ δ₁ * v + K₁ := by
            intro δ₁ hδ₁ j
            have hm : 0 < N.m j := hN.2.2.2.2.2.2.2.2.1 j
            set τ := min δ₁ 1 with hτ
            have hτ0 : 0 < τ := lt_min hδ₁ one_pos
            have hτ1 : τ ≤ δ₁ := min_le_left _ _
            have hτ2 : τ ≤ 1 := min_le_right _ _
            obtain ⟨K, hK⟩ := hV j (N.m j * τ / 4) (by positivity)
            refine ⟨N.m j + 2 * |K| + N.m j * τ / 4 + δ₁ * |K|, ?_⟩
            intro n w v hn hst hw0 hwv hvf
            obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
            have hsd := (hstartdec j (k+1) w hn hst).2
            simp only [Nat.add_sub_cancel] at hsd
            have hlt := hTlt j (k+1) v hn (by rw [hst]; exact WithTop.coe_le_coe.mpr hwv) hvf
            simp only at hlt
            have hrun : h.T v j - h.T w j = v - w := by
              rw [hTdiff w hw0 v hwv j]
              have : ∫ x in w..v, h.rate x j = ∫ x in w..v, (1:ℝ) := by
                apply intervalIntegral.integral_congr
                intro x hx
                rw [Set.uIcc_of_le hwv] at hx
                exact hnp rfl x j (k+1) (hw0.trans hx.1) hn (by rw [hst]; exact WithTop.coe_le_coe.mpr hx.1)
                  (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) hvf)
              rw [this]; simp
            have hTw : h.T w j ≤ w := by
              have h1 := hTdiff 0 le_rfl w hw0 j
              rw [(hTint j).2.1] at h1
              have h2 := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
                hw0 (hII j 0 w le_rfl hw0) intervalIntegrable_const
                (fun x hx => (hrate01 x hx.1 j).2)
              simp at h2; linarith
            obtain ⟨a1, a2⟩ := abs_le.mp (hK k)
            have b := abs_le.mp (hK (k+1))
            push_cast at b
            obtain ⟨b1, b2⟩ := b
            have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
            have f1 : N.m j * τ / 4 ≤ N.m j / 4 := by
              have := mul_le_mul_of_nonneg_left hτ2 hm.le; linarith
            have f2 : N.m j * τ / 4 ≤ N.m j * δ₁ / 4 := by
              have := mul_le_mul_of_nonneg_left hτ1 hm.le; linarith
            have e1 : N.m j * τ / 4 * k ≤ N.m j / 4 * k := mul_le_mul_of_nonneg_right f1 hk0
            have e2 : N.m j * τ / 4 * k ≤ N.m j * δ₁ / 4 * k := mul_le_mul_of_nonneg_right f2 hk0
            have g1 : 3 / 4 * N.m j * k ≤ w + K := by linarith
            have e3 : δ₁ * (3 / 4 * N.m j * k) ≤ δ₁ * (w + K) := mul_le_mul_of_nonneg_left g1 hδ₁.le
            have e4 : δ₁ * w ≤ δ₁ * v := mul_le_mul_of_nonneg_left hwv hδ₁.le
            have e5 : δ₁ * K ≤ δ₁ * |K| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ₁.le
            have e6 : 0 ≤ δ₁ * v := mul_nonneg hδ₁.le (hw0.trans hwv)
            have e7 : 0 ≤ δ₁ * |K| := mul_nonneg hδ₁.le (abs_nonneg _)
            have := le_abs_self K
            linarith
          have hlen : ∀ δ₁ > 0, ∃ K₁, ∀ j n (w v : ℝ), 1 ≤ n → h.start j n = (w : WithTop ℝ) → 0 ≤ w → w ≤ v →
              (v : WithTop ℝ) < h.finish j n → v - w ≤ δ₁ * v + K₁ := by
            intro δ₁ hδ₁
            choose K₁ hK₁ using hper δ₁ hδ₁
            refine ⟨∑ j, |K₁ j|, fun j n w v hn hst hw hwv hvf => ?_⟩
            have := hK₁ j n w v hn hst hw hwv hvf
            have : K₁ j ≤ ∑ j, |K₁ j| := (le_abs_self _).trans
              (Finset.single_le_sum (f := fun j => |K₁ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
            linarith
          have hinc : ∀ (w v : ℝ), 0 ≤ w → w ≤ v → ∀ j, 0 ≤ h.T v j - h.T w j ∧ h.T v j - h.T w j ≤ v - w := by
            intro w v hw hwv j
            rw [hTdiff w hw v hwv j]
            constructor
            · exact intervalIntegral.integral_nonneg hwv (fun x hx => (hrate01 x (hw.trans hx.1) j).1)
            · have := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
                hwv (hII j w v hw (hw.trans hwv)) intervalIntegrable_const
                (fun x hx => (hrate01 x (hw.trans hx.1) j).2)
              simp at this; linarith
          have hWd : ∀ (w v : ℝ), 0 ≤ w → w ≤ v → ∀ i, |W v i - W w i| ≤ G * (v - w) := by
            intro w v hw hwv i
            rw [hWdiff w v i, abs_neg]
            simp only [Matrix.mulVec, dotProduct]
            calc _ ≤ ∑ j, |R N i j * (h.T v j - h.T w j)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j, |R N i j| * (v - w) := Finset.sum_le_sum fun j _ => by
                  rw [abs_mul]
                  have := hinc w v hw hwv j
                  rw [abs_of_nonneg this.1]
                  exact mul_le_mul_of_nonneg_left this.2 (abs_nonneg _)
              _ = (∑ j, |R N i j|) * (v - w) := by rw [Finset.sum_mul]
              _ ≤ G * (v - w) := mul_le_mul_of_nonneg_right (Finset.single_le_sum
                  (f := fun i => ∑ j, |R N i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
                  (Finset.mem_univ i)) (by linarith)
          set δ₁ := δ / (3 * (G + 1)) with hδ₁
          have hδ₁0 : 0 < δ₁ := by positivity
          have hGδ : G * δ₁ ≤ δ / 3 := by
            rw [hδ₁, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
          obtain ⟨K₁, hK₁⟩ := hlen δ₁ hδ₁0
          obtain ⟨Ke, hKe⟩ := herr (δ/3) (by positivity)
          refine ⟨2 * |Ke| + G * |K₁|, ?_⟩
          intro j n w v hn hst hw hwv hvf i
          have l := hK₁ j n w v hn hst hw hwv hvf
          have e1 := hKe v (hw.trans hwv) i
          have e2 := hKe w hw i
          have e3 := hWd w v hw hwv i
          have e4 : G * (v - w) ≤ G * (δ₁ * v + K₁) := mul_le_mul_of_nonneg_left l hGnn
          have e5 : G * δ₁ * v ≤ δ / 3 * v := mul_le_mul_of_nonneg_right hGδ (hw.trans hwv)
          have e6 : G * K₁ ≤ G * |K₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hGnn
          have e7 : δ / 3 * w ≤ δ / 3 * v := mul_le_mul_of_nonneg_left hwv (by positivity)
          have t1 := abs_sub_le (h.Z v i) (W v i) (h.Z w i)
          have t2 := abs_sub_le (W v i) (W w i) (h.Z w i)
          have t3 : |W w i - h.Z w i| = |h.Z w i - W w i| := abs_sub_comm _ _
          have := le_abs_self Ke
          linarith
        have hpj : ∀ a z, pressure N a z = ∑ j, a j * ∑ i, R N i j * z i := by
          intro a z
          simp only [pressure, dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
        have hpjL : ∀ (z z' : Fin I → ℝ) (M : ℝ), (∀ i, |z i - z' i| ≤ M) → ∀ j,
            |∑ i, R N i j * z i - ∑ i, R N i j * z' i| ≤ G * M := by
          intro z z' M hM j
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ i, |R N i j * z i - R N i j * z' i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i, |R N i j| * M := Finset.sum_le_sum fun i _ => by
                rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (hM i) (abs_nonneg _)
            _ ≤ ∑ i, (∑ j', |R N i j'|) * M := Finset.sum_le_sum fun i _ => by
                have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i)
                exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun j' => |R N i j'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) hM0
            _ = G * M := by rw [← Finset.sum_mul]
        -- two activities of one processor cannot both run
        have hsame : ∀ t, 0 ≤ t → ∀ j0 j, h.rate t j0 = 1 → kOf j = kOf j0 → j ≠ j0 → h.rate t j = 0 := by
          intro t ht j0 j h1 hk hne
          have ha := halloc t ht
          have hs := ha.2.1 (kOf j0)
          have hnn := ha.1
          have e := Finset.sum_le_sum_of_subset_of_nonneg (s := ({j0, j} : Finset (Fin J)))
            (f := fun j' => N.A (kOf j0) j' * h.rate t j') (Finset.subset_univ _)
              (fun j' _ _ => mul_nonneg (hAnn _ _) (hnn j'))
          rw [Finset.sum_pair hne.symm] at e
          try simp only at e
          rw [hkOf' j0, h1, show N.A (kOf j0) j = 1 from hk ▸ hkOf' j] at e
          have := hnn j
          linarith
        -- feasibility of a mixed allocation
        have hfeasMix : ∀ t, 0 ≤ t → ∀ b ∈ extremeAllocs N, (∀ j ∈ before s h t, b j = 1) →
            (∀ j, b j = h.rate t j ∨ ∀ i, 0 < b j → N.B j i.succ = 1 → 2 * (J:ℝ) ≤ h.Z t i) →
            h.rate t ∈ physicallyFeasible N (snapshot s h t) true →
            b ∈ physicallyFeasible N (snapshot s h t) true := by
          intro t ht b hb hU hmix hrf
          refine ⟨hb.1, fun _ => hU, ?_⟩
          intro i
          show (∑ j : Fin J, if 0 < b j ∧ j ∉ before s h t then N.B j i.succ else 0) ≤
            h.Z t i - ∑ j ∈ before s h t, N.B j i.succ
          have hJ1 : (∑ j : Fin J, if 0 < b j ∧ j ∉ before s h t then N.B j i.succ else 0) ≤ J := by
            have : (∑ j : Fin J, if 0 < b j ∧ j ∉ before s h t then N.B j i.succ else 0) ≤ ∑ _j : Fin J, (1:ℝ) :=
              Finset.sum_le_sum fun j _ => by split_ifs <;> first | exact hBle _ _ | norm_num
            simpa using this
          have hJ2 : (∑ j ∈ before s h t, N.B j i.succ) ≤ J := by
            have : (∑ j ∈ before s h t, N.B j i.succ) ≤ ∑ _j : Fin J, (1:ℝ) :=
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hBnn _ _)).trans
                (Finset.sum_le_sum fun j _ => hBle _ _)
            simpa using this
          by_cases hex : ∃ j, 0 < b j ∧ N.B j i.succ = 1 ∧ b j ≠ h.rate t j
          · obtain ⟨j, hbj, hB, hne⟩ := hex
            have hZ := ((hmix j).resolve_left hne) i hbj hB
            linarith
          · push_neg at hex
            refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hrf.2.2 i)
            by_cases hc : 0 < b j ∧ j ∉ before s h t
            · rw [if_pos hc]
              rcases hN.2.1 j i.succ with hB | hB
              · rw [hB]; split_ifs <;> simp
              · have := hex j hc.1 hB
                rw [if_pos ⟨this ▸ hc.1, hc.2⟩]
            · rw [if_neg hc]; split_ifs <;> first | exact le_rfl | exact hBnn _ _
        -- the initial residual episodes last a bounded time
        have hinit : ∃ Rm, ∀ j0 (u : ℝ), 0 ≤ u → (s.residual j0).isSome → (u : WithTop ℝ) < h.finish j0 1 →
            u ≤ Rm := by
          refine ⟨∑ j, (s.residual j).getD 0, fun j0 u hu hsome hfu => ?_⟩
          obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hsome
          have hst : h.start j0 1 = ((0:ℝ) : WithTop ℝ) := by rw [hres0 j0 r hr]; rfl
          have hrate1 : ∀ x, 0 ≤ x → x ≤ u → h.rate x j0 = 1 := fun x hx hxu =>
            hnp rfl x j0 1 hx le_rfl (by rw [hst]; exact WithTop.coe_le_coe.mpr hx)
              (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hxu) hfu)
          have hTu : h.T u j0 = u := by
            rw [((hTint j0).2.2 u hu).2]
            rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ)) (fun x hx => by
              rw [Set.uIcc_of_le hu] at hx; exact hrate1 x hx.1 hx.2)]
            simp
          have hlt := hTlt j0 1 u le_rfl (by rw [hst]; exact WithTop.coe_le_coe.mpr hu) hfu
          have hV1 : BellWilliams2001.ThresholdPolicy.partialSum
              (fun l => (delayedPrimitives N P s).eta j0 l ω) 1 = r := by
            simp [BellWilliams2001.ThresholdPolicy.partialSum, delayedPrimitives, hr]
          simp only at hlt
          rw [hTu, hV1] at hlt
          have hle : r ≤ ∑ j, (s.residual j).getD 0 := by
            have := Finset.single_le_sum (f := fun j => (s.residual j).getD 0) (fun j _ => ?_)
              (Finset.mem_univ j0)
            · simpa [hr] using this
            · cases hj : s.residual j with
              | none => simp
              | some r' => simpa using hsL.1 j r' hj
          linarith
        have hZb : ∀ M : ℝ, ∃ C, ∀ u, 0 ≤ u → u ≤ M → ∀ i, |h.Z u i| ≤ C := by
          intro M
          obtain ⟨K1, hK1⟩ := herr 1 one_pos
          refine ⟨∑ i, (s.queue i : ℝ) + G * |M| + |M| + |K1|, fun u hu huM i => ?_⟩
          have e := hK1 u hu i
          have hTu : ∀ j, 0 ≤ h.T u j ∧ h.T u j ≤ u := by
            intro j
            have e0 := hTdiff 0 le_rfl u hu j
            rw [(hTint j).2.1, sub_zero] at e0
            rw [e0]
            constructor
            · exact intervalIntegral.integral_nonneg hu (fun x hx => (hrate01 x hx.1 j).1)
            · have := intervalIntegral.integral_mono_on (f := fun x => h.rate x j) (g := fun _ => (1:ℝ))
                hu (hII j 0 u le_rfl hu) intervalIntegrable_const (fun x hx => (hrate01 x hx.1 j).2)
              simpa using this
          have hRT : |(Matrix.mulVec (R N) (h.T u)) i| ≤ G * u := by
            calc |(Matrix.mulVec (R N) (h.T u)) i| ≤ ∑ j, |R N i j| * u := by
                  simp only [Matrix.mulVec, dotProduct]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                  rw [abs_mul, abs_of_nonneg (hTu j).1]
                  exact mul_le_mul_of_nonneg_left (hTu j).2 (abs_nonneg _)
              _ = (∑ j, |R N i j|) * u := by rw [Finset.sum_mul]
              _ ≤ G * u := mul_le_mul_of_nonneg_right (Finset.single_le_sum
                  (f := fun i => ∑ j, |R N i j|) (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
                  (Finset.mem_univ i)) hu
          have hq : (s.queue i : ℝ) ≤ ∑ i, (s.queue i : ℝ) :=
            Finset.single_le_sum (f := fun i => (s.queue i : ℝ)) (fun i _ => Nat.cast_nonneg _)
              (Finset.mem_univ i)
          have hWu : W u i = (s.queue i : ℝ) - (Matrix.mulVec (R N) (h.T u)) i := rfl
          have hMa : u ≤ |M| := huM.trans (le_abs_self M)
          have hGu : G * u ≤ G * |M| := mul_le_mul_of_nonneg_left hMa hGnn
          have h1 := abs_le.mp hRT
          have h2 := abs_le.mp e
          have h3 := le_abs_self K1
          have hq0 : (0:ℝ) ≤ s.queue i := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> linarith
        -- an open non-initial episode at u was not open just before its start
        have hnotbef : ∀ j0 n (w u : ℝ), 1 ≤ n → ¬ (n = 1 ∧ (s.residual j0).isSome) →
            h.start j0 n = (w : WithTop ℝ) → w ≤ u → (u : WithTop ℝ) < h.finish j0 n → j0 ∉ before s h w := by
          intro j0 n w u hn hnot hst hwu hfu hbef
          simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hbef
          obtain ⟨n', hn', hst', hfi'⟩ := hbef
          have hmono : ∀ a b, 1 ≤ a → a ≤ b → h.start j0 a ≤ h.start j0 b := by
            intro a b ha hab
            induction b, hab using Nat.le_induction with
            | base => exact le_rfl
            | succ b hab ih =>
              exact ih.trans ((hepi j0 b (ha.trans hab)).2.1.trans (hepi j0 b (ha.trans hab)).2.2)
          have hfs : ∀ a b, 1 ≤ a → a < b → h.finish j0 a ≤ h.start j0 b := fun a b ha hab =>
            (hepi j0 a ha).2.2.trans (hmono (a+1) b (by omega) hab)
          rcases lt_trichotomy n' n with hlt | heq | hgt
          · have := hfs n' n hn' hlt
            rw [hst] at this
            exact absurd (lt_of_lt_of_le hfi' this) (lt_irrefl _)
          · subst heq
            rcases hst' with h1 | ⟨_, h2, h3⟩
            · rw [hst] at h1; exact lt_irrefl _ h1
            · exact hnot ⟨h2, h3⟩
          · have h1 := hfs n n' hn hgt
            rcases hst' with h2 | ⟨_, h2, _⟩
            · have : h.finish j0 n < (u : WithTop ℝ) :=
                lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (WithTop.coe_le_coe.mpr hwu))
              exact lt_asymm this hfu
            · omega
        have hrate01' : ∀ t, 0 ≤ t → ∀ j, 0 ≤ h.rate t j ∧ h.rate t j ≤ 1 :=
          fun t ht j => halloc01 _ (halloc t ht) j
        intro ε hε
        have hGnn' : 0 ≤ G := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
        set JG : ℝ := (J:ℝ) * G with hJG
        have hJG0 : 0 ≤ JG := mul_nonneg (Nat.cast_nonneg _) hGnn'
        set δ : ℝ := ε / (JG * ((K:ℝ) + 1) + 1) with hδ
        have hδ0 : 0 < δ := by positivity
        have hδJG : JG * ((K:ℝ) + 1) * δ ≤ ε := by
          have hpos : 0 < JG * ((K:ℝ) + 1) + 1 := by positivity
          have : (JG * ((K:ℝ) + 1) + 1) * δ = ε := by rw [hδ]; field_simp
          have : 0 ≤ δ := hδ0.le
          nlinarith
        obtain ⟨K0, hK0⟩ := hdZ δ hδ0
        obtain ⟨Rm, hRm⟩ := hinit
        obtain ⟨C0, hC0⟩ := hZb Rm
        refine ⟨JG * (2 * J + |K0|) + K * (JG * |K0| + 2 * JG * |C0|), fun u hu hu0 => ?_⟩
        set Θ : ℝ := 2 * (J:ℝ) + δ * u + |K0| with hΘ
        set z' : Fin I → ℝ := fun i => if Θ ≤ h.Z u i then h.Z u i else 0 with hz'
        have hz'nn : ∀ i, 0 ≤ z' i := by
          intro i; simp only [hz']; split_ifs
          · exact hZnn u hu0 i
          · exact le_rfl
        have hzz' : ∀ i, |h.Z u i - z' i| ≤ Θ := by
          intro i; simp only [hz']; split_ifs with hc
          · simp; positivity
          · rw [sub_zero, abs_of_nonneg (hZnn u hu0 i)]; push_neg at hc; exact hc.le
        obtain ⟨as, has, hasmax, hascon⟩ := hEAA z' hz'nn
        have hasp : 0 ≤ pressure N as z' := hmax0 z' as has hasmax
        have has01 : ∀ j, 0 ≤ as j ∧ as j ≤ 1 := halloc01 _ has.1
        have hasZ : ∀ j, ∀ i, 0 < as j → N.B j i.succ = 1 → Θ ≤ h.Z u i := by
          intro j i hj hB
          have hcon : i ∈ constituentBuffers N as := by
            show 0 < ∑ j, as j * N.B j i.succ
            have hle : as j * N.B j i.succ ≤ ∑ j, as j * N.B j i.succ :=
              Finset.single_le_sum (f := fun j => as j * N.B j i.succ)
                (fun j _ => mul_nonneg (has01 j).1 (hBnn j _)) (Finset.mem_univ j)
            rw [hB, mul_one] at hle; linarith
          have hzi := hascon i hcon
          by_contra hc
          simp only [hz', if_neg hc] at hzi
          exact lt_irrefl _ hzi
        -- pressure of as at the true buffer levels
        have hasZu : -(JG * Θ) ≤ pressure N as (h.Z u) := by
          have : |pressure N as (h.Z u) - pressure N as z'| ≤ JG * Θ := by
            rw [hpj, hpj, ← Finset.sum_sub_distrib]
            calc _ ≤ ∑ j, |as j * ∑ i, R N i j * h.Z u i - as j * ∑ i, R N i j * z' i| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin J, G * Θ := Finset.sum_le_sum fun j _ => by
                  rw [← mul_sub, abs_mul]
                  have := hpjL _ _ Θ hzz' j
                  have h1 : |as j| ≤ 1 := by rw [abs_of_nonneg (has01 j).1]; exact (has01 j).2
                  calc |as j| * _ ≤ 1 * (G * Θ) := mul_le_mul h1 this (abs_nonneg _) zero_le_one
                    _ = G * Θ := one_mul _
              _ = JG * Θ := by simp [hJG]; ring
          have := (abs_le.mp this).1
          linarith
        have hΘJ : 2 * (J:ℝ) ≤ Θ := by
          have := mul_nonneg hδ0.le hu0; have := abs_nonneg K0; rw [hΘ]; linarith
        obtain ⟨hMPu1, hMPu2⟩ := hM u hu
        -- committed processors at u
        set S : Set (Fin K) := {k | ∃ j' ∈ before s h u, kOf j' = k} with hS
        have hbext := hhyb (h.rate u) hMPu1.1 as has S
        have hbfeas := hfeasMix u hu0 _ hbext
          (fun j hj => by
            have hjS : kOf j ∈ S := ⟨j, hj, rfl⟩
            simp only [if_pos hjS]; exact hbef1 u hu0 j hj)
          (fun j => by
            by_cases hjS : kOf j ∈ S
            · left; simp only [if_pos hjS]
            · right; intro i hbj hB
              simp only [if_neg hjS] at hbj
              exact hΘJ.trans (hasZ j i hbj hB))
          hMPu1.2
        have hpb := hMPu2 _ ⟨hbext, hbfeas⟩
        set E : ℝ := JG * (δ * u + |K0|) + 2 * JG * |C0| with hE
        have hE0 : 0 ≤ E := by
          have := mul_nonneg hδ0.le hu0; have := abs_nonneg K0; have := abs_nonneg C0
          have := mul_nonneg hJG0 (add_nonneg (mul_nonneg hδ0.le hu0) (abs_nonneg K0))
          have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hJG0) (abs_nonneg C0)
          rw [hE]; linarith
        have hDbound : ∀ (k : Fin K) (z z'' : Fin I → ℝ) (M : ℝ), 0 ≤ M → (∀ i, |z i - z'' i| ≤ M) →
            |(∑ j ∈ Finset.univ.filter (fun j => kOf j = k), (h.rate u j - as j) * ∑ i, R N i j * z i) -
              ∑ j ∈ Finset.univ.filter (fun j => kOf j = k), (h.rate u j - as j) * ∑ i, R N i j * z'' i|
              ≤ JG * M := by
          intro k z z'' M hM0 hMz
          rw [← Finset.sum_sub_distrib]
          calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
                |(h.rate u j - as j) * ∑ i, R N i j * z i - (h.rate u j - as j) * ∑ i, R N i j * z'' i| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j => kOf j = k), G * M := Finset.sum_le_sum fun j _ => by
                rw [← mul_sub, abs_mul]
                have h1 := hpjL z z'' M hMz j
                have h2 : |h.rate u j - as j| ≤ 1 := by
                  have r1 := hrate01' u hu0 j; have r2 := has01 j
                  rw [abs_le]; constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2]
                calc |h.rate u j - as j| * _ ≤ 1 * (G * M) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
                  _ = G * M := one_mul _
            _ ≤ ∑ _j : Fin J, G * M := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => mul_nonneg hGnn' hM0)
            _ = JG * M := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hJG]; ring
        have hD0 : ∀ k : Fin K,
            (∑ j ∈ Finset.univ.filter (fun j => kOf j = k), (h.rate u j - as j) * ∑ i, R N i j * (0 : Fin I → ℝ) i) = 0 := by
          intro k; simp
        have hDk : ∀ k ∈ S, -E ≤ ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
            (h.rate u j - as j) * ∑ i, R N i j * h.Z u i := by
          intro k hk
          obtain ⟨j0, hj0, hj0k⟩ := hk
          have hj0' := hj0
          simp only [before, Finset.mem_filter, Finset.mem_univ, true_and] at hj0'
          obtain ⟨n, hn, hst, hfi⟩ := hj0'
          have hr1 : h.rate u j0 = 1 := hbef1 u hu0 j0 hj0
          by_cases hc : n = 1 ∧ (s.residual j0).isSome
          · -- initial residual episode: u ≤ Rm
            obtain ⟨rfl, hsome⟩ := hc
            have huR : u ≤ Rm := hRm j0 u hu0 hsome hfi
            have hb := hDbound k (h.Z u) 0 |C0| (abs_nonneg _) (fun i => by
              simp only [Pi.zero_apply, sub_zero]; exact (hC0 u hu0 huR i).trans (le_abs_self _))
            rw [hD0 k, sub_zero] at hb
            have := (abs_le.mp hb).1
            have := mul_nonneg hJG0 (add_nonneg (mul_nonneg hδ0.le hu0) (abs_nonneg K0))
            have := mul_nonneg hJG0 (abs_nonneg C0)
            rw [hE]; linarith
          · have hlt : h.start j0 n < (u : WithTop ℝ) := by
              rcases hst with h1 | ⟨_, h2, h3⟩
              · exact h1
              · exact absurd ⟨h2, h3⟩ hc
            obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hlt)
            have hw' : h.start j0 n = (w : WithTop ℝ) := hw.symm
            have hwu : w ≤ u := by rw [hw'] at hlt; exact (WithTop.coe_lt_coe.mp hlt).le
            have hw0 : 0 ≤ w := by
              have := (hepi j0 n hn).1; rw [hw'] at this; exact WithTop.coe_le_coe.mp (by simpa using this)
            have hwdec : w ∈ h.decisions := (hstartdec j0 n w hn hw').1
            have hdz : ∀ i, |h.Z u i - h.Z w i| ≤ δ * u + |K0| := fun i =>
              (hK0 j0 n w u hn hw' hw0 hwu hfi i).trans (by linarith only [le_abs_self K0])
            have hnb := hnotbef j0 n w u hn hc hw' hwu hfi
            have hrw1 : h.rate w j0 = 1 := hnp rfl w j0 n hw0 hn (le_of_eq hw')
              (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hwu) hfi)
            have hblock : ∀ j, kOf j = k → h.rate w j = h.rate u j := by
              intro j hj
              by_cases hjj : j = j0
              · rw [hjj, hrw1, hr1]
              · rw [hsame w hw0 j0 j hrw1 (hj.trans hj0k.symm) hjj,
                  hsame u hu0 j0 j hr1 (hj.trans hj0k.symm) hjj]
            obtain ⟨hMPw1, hMPw2⟩ := hM w hwdec
            have hb'ext := hhyb (h.rate w) hMPw1.1 as has ({k}ᶜ : Set (Fin K))
            have hb'feas := hfeasMix w hw0 _ hb'ext
              (fun j hj => by
                have hkj : kOf j ∈ ({k}ᶜ : Set (Fin K)) := by
                  rw [Set.mem_compl_singleton_iff]; intro hjk
                  have hjne : j ≠ j0 := fun e => hnb (e ▸ hj)
                  have h1 := hbef1 w hw0 j hj
                  have h0 := hsame w hw0 j0 j hrw1 (hjk.trans hj0k.symm) hjne
                  rw [h1] at h0; exact one_ne_zero h0
                simp only [if_pos hkj]; exact hbef1 w hw0 j hj)
              (fun j => by
                by_cases hkj : kOf j ∈ ({k}ᶜ : Set (Fin K))
                · left; simp only [if_pos hkj]
                · right; intro i hbj hB
                  simp only [if_neg hkj] at hbj
                  have h1 := hasZ j i hbj hB
                  have h2 := (abs_le.mp (hdz i)).2
                  rw [hΘ] at h1
                  linarith only [h1, h2])
              hMPw1.2
            have hpw := hMPw2 _ ⟨hb'ext, hb'feas⟩
            have hid' : ∀ T : Set (Fin K), T = {k}ᶜ → pressure N (h.rate w) (h.Z w) -
                pressure N (fun j => if kOf j ∈ T then h.rate w j else as j) (h.Z w) =
                ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
                  (h.rate u j - as j) * ∑ i, R N i j * h.Z w i := by
              intro T hT; subst hT
              rw [hpj, hpj, ← Finset.sum_sub_distrib, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro j _
              by_cases hj : kOf j = k
              · have : kOf j ∉ ({k}ᶜ : Set (Fin K)) := by
                  rw [Set.mem_compl_singleton_iff, not_not]; exact hj
                rw [if_neg this, if_pos hj, hblock j hj]; ring
              · have : kOf j ∈ ({k}ᶜ : Set (Fin K)) := by
                  rw [Set.mem_compl_singleton_iff]; exact hj
                rw [if_pos this, if_neg hj]; ring
            have hid := hid' _ rfl
            have hb := hDbound k (h.Z u) (h.Z w) (δ * u + |K0|)
              (add_nonneg (mul_nonneg hδ0.le hu0) (abs_nonneg K0)) hdz
            have := (abs_le.mp hb).1
            have := mul_nonneg hJG0 (abs_nonneg C0)
            rw [hE]; linarith only [this, hpw, hid, (abs_le.mp hb).1]
        -- assemble
        have hsplit' : ∀ T : Set (Fin K), T = S → pressure N (fun j => if kOf j ∈ T then h.rate u j else as j) (h.Z u) -
            pressure N as (h.Z u) = ∑ k : Fin K, ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
              (if kOf j ∈ T then (h.rate u j - as j) * ∑ i, R N i j * h.Z u i else 0) := by
          intro T _
          rw [Finset.sum_fiberwise Finset.univ kOf
            (fun j => if kOf j ∈ T then (h.rate u j - as j) * ∑ i, R N i j * h.Z u i else 0),
            hpj, hpj, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro j _
          split_ifs <;> ring
        have hterm' : ∀ T : Set (Fin K), T = S → ∀ k : Fin K, -E ≤ ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
            (if kOf j ∈ T then (h.rate u j - as j) * ∑ i, R N i j * h.Z u i else 0) := by
          intro T hT k
          by_cases hk : k ∈ T
          · have e : ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
                (if kOf j ∈ T then (h.rate u j - as j) * ∑ i, R N i j * h.Z u i else 0) =
                ∑ j ∈ Finset.univ.filter (fun j => kOf j = k), (h.rate u j - as j) * ∑ i, R N i j * h.Z u i := by
              apply Finset.sum_congr rfl; intro j hj
              rw [Finset.mem_filter] at hj
              rw [if_pos (hj.2 ▸ hk)]
            rw [e]; exact hDk k (hT ▸ hk)
          · have e : ∑ j ∈ Finset.univ.filter (fun j => kOf j = k),
                (if kOf j ∈ T then (h.rate u j - as j) * ∑ i, R N i j * h.Z u i else 0) = 0 := by
              apply Finset.sum_eq_zero; intro j hj
              rw [Finset.mem_filter] at hj
              rw [if_neg (hj.2 ▸ hk)]
            rw [e]; linarith only [hE0]
        have hsplit := hsplit' S rfl
        have hterm := hterm' S rfl
        have hsum := Finset.sum_le_sum (s := Finset.univ) (fun k (_ : k ∈ Finset.univ) => hterm k)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        have hfin : JG * Θ + (K:ℝ) * E = JG * (2 * J + |K0|) + K * (JG * |K0| + 2 * JG * |C0|) +
            JG * ((K:ℝ) + 1) * δ * u := by rw [hΘ, hE]; ring
        have hεu := mul_le_mul_of_nonneg_right hδJG hu0
        linarith only [hpb, hsplit, hsum, hfin, hεu, hasZu]
      have hpressS : ∀ ε > 0, ∃ D, ∀ t, 0 ≤ t → -(D + ε * t) ≤ pressure N (h.rate t) (h.Z t) := by
        intro ε hε
        obtain ⟨D, hD⟩ := hpressDec ε hε
        refine ⟨D, fun t ht => ?_⟩
        obtain ⟨u, hu, hu0, hut, hr, hz⟩ := hlast t ht
        rw [hr, hz]
        have := hD u hu hu0
        have : ε * u ≤ ε * t := mul_le_mul_of_nonneg_left hut hε.le
        linarith
      have hstep : ∀ ε > 0, ∃ K', ∀ u, 0 ≤ u → ∑ i, W (u+1) i ^ 2 ≤ ∑ i, W u i ^ 2 + ε * (u + 1) + K' := by
        intro ε hε
        set c := ε / (4 * ((I:ℝ) * G + 1)) with hc
        have hIG : 0 ≤ (I:ℝ) * G := mul_nonneg (Nat.cast_nonneg _) hGnn
        have hc0 : 0 < c := by positivity
        have hcIG : (I:ℝ) * G * c ≤ ε / 4 := by
          have : c * (4 * ((I:ℝ) * G + 1)) = ε := by rw [hc]; field_simp
          linarith
        obtain ⟨K, hK⟩ := herr c hc0
        obtain ⟨D, hD⟩ := hpressS (ε/4) (by positivity)
        refine ⟨2 * (D + (I:ℝ) * G * (G + |K|)) + (I:ℝ) * G^2, fun u hu => ?_⟩
        set a : Fin J → ℝ := fun j => h.T (u+1) j - h.T u j with ha
        have ha01 : ∀ j, 0 ≤ a j ∧ a j ≤ 1 := fun j => hTinc u hu j
        set Δ := Matrix.mulVec (R N) a with hΔ
        have hWu1 : ∀ i, W (u+1) i = W u i - Δ i := by
          intro i; have := hWdiff u (u+1) i; rw [hΔ]; linarith
        have hfint : IntervalIntegrable (fun x => ∑ i, W u i * ∑ j, R N i j * h.rate x j) volume u (u+1) := by
          have := IntervalIntegrable.sum (μ := volume) (a := u) (b := u+1) (Finset.univ : Finset (Fin I))
            (f := fun i x => W u i * ∑ j, R N i j * h.rate x j) (fun i _ => by
              apply IntervalIntegrable.const_mul
              have := IntervalIntegrable.sum (μ := volume) (a := u) (b := u+1) (Finset.univ : Finset (Fin J))
                (f := fun j x => R N i j * h.rate x j) (fun j _ => (hII j u (u+1) hu (by linarith)).const_mul _)
              rw [Finset.sum_fn] at this; exact this)
          rw [Finset.sum_fn] at this; exact this
        have hint : ∑ i, W u i * Δ i = ∫ x in u..u+1, ∑ i, W u i * ∑ j, R N i j * h.rate x j := by
          rw [intervalIntegral.integral_finset_sum (fun i _ => ?_)]
          · apply Finset.sum_congr rfl; intro i _
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum (fun j _ => ?_)]
            · congr 1; simp only [hΔ, Matrix.mulVec, dotProduct, ha]; apply Finset.sum_congr rfl; intro j _
              rw [intervalIntegral.integral_const_mul, hTdiff u hu (u+1) (by linarith) j]
            · exact (hII j u (u+1) hu (by linarith)).const_mul _
          · apply IntervalIntegrable.const_mul
            have := IntervalIntegrable.sum (μ := volume) (a := u) (b := u+1) (Finset.univ : Finset (Fin J))
              (f := fun j x => R N i j * h.rate x j) (fun j _ => (hII j u (u+1) hu (by linarith)).const_mul _)
            rw [Finset.sum_fn] at this; exact this
        have hpt : ∀ x ∈ Set.Icc u (u+1), -(D + ε/4*(u+1) + (I:ℝ) * G * (G + c * (u+1) + |K|)) ≤
            ∑ i, W u i * ∑ j, R N i j * h.rate x j := by
          intro x hx
          have hx0 : 0 ≤ x := hu.trans hx.1
          have hp : -(D + ε/4*(u+1)) ≤ pressure N (h.rate x) (h.Z x) := by
            have := hD x hx0
            have : ε/4*x ≤ ε/4*(u+1) := mul_le_mul_of_nonneg_left hx.2 (by positivity)
            linarith
          simp only [pressure, dotProduct, Matrix.mulVec] at hp
          have hRr : ∀ i, |∑ j, R N i j * h.rate x j| ≤ G := fun i => by
            have := hRa (h.rate x) (hrate01 x hx0) i; simpa [Matrix.mulVec, dotProduct] using this
          have hterm : ∀ i, -(G * (G + c * (u+1) + |K|)) ≤ (W u i - h.Z x i) * ∑ j, R N i j * h.rate x j := by
            intro i
            have e1 := hWclose u hu x hx.1 hx.2 i
            have e2 := hK x hx0 i
            have e3 : |W u i - h.Z x i| ≤ G + c * (u+1) + |K| := by
              have : |W u i - h.Z x i| ≤ |W x i - W u i| + |h.Z x i - W x i| := by
                rw [abs_sub_comm (W x i)]
                calc |W u i - h.Z x i| = |(W u i - W x i) + (W x i - h.Z x i)| := by ring_nf
                  _ ≤ |W u i - W x i| + |W x i - h.Z x i| := abs_add_le _ _
                  _ = _ := by rw [abs_sub_comm (W x i)]
              have : c * x ≤ c * (u+1) := mul_le_mul_of_nonneg_left hx.2 hc0.le
              have := le_abs_self K
              linarith
            have := abs_mul (W u i - h.Z x i) (∑ j, R N i j * h.rate x j)
            have h4 : |(W u i - h.Z x i) * ∑ j, R N i j * h.rate x j| ≤ (G + c * (u+1) + |K|) * G := by
              rw [this]; exact mul_le_mul e3 (hRr i) (abs_nonneg _) (by have := abs_nonneg K; have := mul_nonneg hc0.le (show (0:ℝ) ≤ u+1 by linarith); linarith)
            have := neg_abs_le ((W u i - h.Z x i) * ∑ j, R N i j * h.rate x j)
            linarith
          have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) => hterm i)
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
          have hsplit : ∑ i, W u i * ∑ j, R N i j * h.rate x j =
              ∑ i, h.Z x i * ∑ j, R N i j * h.rate x j + ∑ i, (W u i - h.Z x i) * ∑ j, R N i j * h.rate x j := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
          rw [hsplit]
          linarith
        have hlow : -(D + ε/4*(u+1) + (I:ℝ) * G * (G + c * (u+1) + |K|)) ≤ ∑ i, W u i * Δ i := by
          rw [hint]
          have := intervalIntegral.integral_mono_on (f := fun _ => -(D + ε/4*(u+1) + (I:ℝ) * G * (G + c * (u+1) + |K|)))
            (g := fun x => ∑ i, W u i * ∑ j, R N i j * h.rate x j) (show u ≤ u + 1 by linarith)
            intervalIntegrable_const hfint hpt
          simpa using this
        have hΔb : ∀ i, Δ i ^ 2 ≤ G ^ 2 := fun i => by
          have := hRa a ha01 i; rw [← hΔ] at this; exact sq_le_sq' (abs_le.mp this).1 (abs_le.mp this).2
        have h1 : ∑ i, Δ i ^ 2 ≤ ∑ _i : Fin I, G^2 := Finset.sum_le_sum fun i _ => hΔb i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hexp : ∑ i, W (u+1) i ^ 2 = ∑ i, W u i ^ 2 - 2 * ∑ i, W u i * Δ i + ∑ i, Δ i ^ 2 := by
          simp only [hWu1]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
        have h2 : (I:ℝ) * G * (c * (u+1)) ≤ ε / 4 * (u+1) := by
          have := mul_le_mul_of_nonneg_right hcIG (show 0 ≤ u + 1 by linarith)
          rw [← mul_assoc]; exact this
        rw [hexp]
        linarith
      have hWbd : ∀ ε > 0, ∃ K'', ∀ t, 0 ≤ t → ∀ i, |W t i| ≤ ε * t + K'' := by
        intro ε hε
        clear * - hstep hWclose hε
        set e' := ε ^ 2 / 8 with he'
        have he'0 : 0 < e' := by positivity
        obtain ⟨K', hK'⟩ := hstep e' he'0
        set E : ℝ → ℝ := fun t => ∑ i, W t i ^ 2 with hE
        have hind : ∀ n : ℕ, E n ≤ E 0 + n * K' + e' * (n:ℝ)^2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have := hK' n (Nat.cast_nonneg n)
            push_cast
            simp only [hE] at ih this ⊢
            have := mul_nonneg he'0.le (Nat.cast_nonneg (α := ℝ) n)
            linarith
        set A := E 0 + K' ^ 2 / (4 * e') with hA
        have hE0 : 0 ≤ E 0 := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hA0 : 0 ≤ A := by positivity
        set M := 1 + A with hM
        have hWn : ∀ n : ℕ, ∀ i, |W n i| ≤ M + ε / 2 * (n + 1) := by
          intro n i
          have h1 : W n i ^ 2 ≤ E n := Finset.single_le_sum (f := fun i => W n i ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ i)
          have h2 := hind n
          have h3 : (n:ℝ) * K' ≤ e' * n^2 + K'^2 / (4 * e') := by
            have : (2 * e' * n - K')^2 ≥ 0 := sq_nonneg _
            have h4 : K'^2 / (4 * e') * (4 * e') = K'^2 := by field_simp
            have h9 : 0 ≤ 4 * e' * (e' * n^2 + K'^2 / (4 * e') - n * K') := by linarith
            have := (mul_nonneg_iff_of_pos_left (by positivity : (0:ℝ) < 4 * e')).mp h9
            linarith
          have h5 : W n i ^ 2 ≤ (M + ε / 2 * (n + 1)) ^ 2 := by
            have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
            have h6 : e' * n^2 + e' * n^2 ≤ (ε/2)^2 * (n+1)^2 := by
              rw [he']; have := mul_nonneg (sq_nonneg ε) hn0; have := sq_nonneg ε; linarith
            have h7 : W n i ^ 2 ≤ A + (ε/2)^2 * (n+1)^2 := by
              have : E n ≤ A + (e' * n^2 + e' * n^2) := by rw [hA]; linarith
              linarith
            have hy : 0 ≤ ε / 2 * (n + 1) := by positivity
            have h8 : A + (ε/2)^2 * (n+1)^2 ≤ (M + ε / 2 * (n + 1)) ^ 2 := by
              rw [hM]; have := sq_nonneg A; have := mul_nonneg (by linarith : (0:ℝ) ≤ 1 + A) hy; linarith
            linarith
          have hb : 0 ≤ M + ε / 2 * (n + 1) := by positivity
          by_contra hc; push_neg at hc
          have : (M + ε / 2 * (n + 1))^2 < |W n i| ^ 2 := by
            exact pow_lt_pow_left₀ hc hb (by norm_num)
          rw [sq_abs] at this; linarith
        refine ⟨M + G + ε / 2, fun t ht i => ?_⟩
        set n := ⌊t⌋₊ with hn
        have hn1 : (n:ℝ) ≤ t := Nat.floor_le ht
        have hn2 : t < n + 1 := Nat.lt_floor_add_one t
        have hc := hWclose n (Nat.cast_nonneg n) t hn1 hn2.le i
        have := hWn n i
        have := abs_sub_abs_le_abs_sub (W t i) (W n i)
        have := mul_le_mul_of_nonneg_left hn1 hε.le; have := mul_nonneg hε.le ht
        linarith
      intro i
      rw [Metric.tendsto_atTop]
      intro ε hε
      clear * - herr hWbd hε
      obtain ⟨K1, hK1⟩ := herr (ε/4) (by positivity)
      obtain ⟨K2, hK2⟩ := hWbd (ε/4) (by positivity)
      refine ⟨max 1 (4 * (|K1| + |K2|) / ε + 1), fun t ht => ?_⟩
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have ht2 : 4 * (|K1| + |K2|) / ε + 1 ≤ t := le_trans (le_max_right _ _) ht
      have htpos : 0 < t := by linarith
      have e1 := hK1 t htpos.le i
      have e2 := hK2 t htpos.le i
      have hZ : |h.Z t i| ≤ ε / 2 * t + (|K1| + |K2|) := by
        have := abs_sub_abs_le_abs_sub (h.Z t i) (W t i)
        have := le_abs_self K1; have := le_abs_self K2
        linarith
      have hK : (|K1| + |K2|) < ε / 2 * t := by
        have : 4 * (|K1| + |K2|) / ε < t := by linarith
        rw [div_lt_iff₀ hε] at this; have := mul_pos htpos hε; linarith
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htpos, div_lt_iff₀ htpos]
      linarith)
