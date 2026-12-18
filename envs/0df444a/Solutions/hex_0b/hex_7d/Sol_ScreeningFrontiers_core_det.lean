-- Prove2me | solution 1 for ScreeningFrontiers.core_det
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:27.5916+00:00
-- url     : https://prove2.me/submissions/d9148063-41a8-4ecc-9f6b-4ed8d41b18d1

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery
import Theorems.hex_85.hex_9f.Thm_ScreeningFrontiers_approx_core
import Theorems.hex_88.hex_b8.Thm_ScreeningFrontiers_chain_optimum_exists

open MeasureTheory Set ScreeningFrontiers

lemma cdc_attain {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (htl : tl < th) (v : X → ℝ → ℝ)
    (hv : ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th))
    (hvmono : ∀ x, MonotoneOn (v x) (Icc tl th))
    (Y : Set X) (hY : IsCompact Y) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ x ∈ Y, ∀ y ∈ Y, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))
    (μ : Measure ℝ) (hμ : IsTypeDistribution (Icc tl th) μ)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) μ lam) :
    ∃ m : Mech X, Feasible v (Icc tl th) Y μ m ∧
      ∀ m' : Mech X, Feasible v (Icc tl th) Y μ m' → objective v μ lam m' ≤ objective v μ lam m := by
  have htlI : tl ∈ Icc tl th := ⟨le_rfl, htl.le⟩
  have hthI : th ∈ Icc tl th := ⟨htl.le, le_rfl⟩
  have hcx : ∀ s ∈ Icc tl th, Continuous (fun x => v x s) := by
    intro s hs
    rw [← continuousOn_univ]
    exact hv.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨Set.mem_univ _, hs⟩)
  have key : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → r x y →
      v y tl - v x tl < v y th - v x th := fun x hx y hy hne hxy =>
    hsid x hx y hy hxy hne htlI hthI htl
  refine chain_optimum_exists (Icc tl th) isCompact_Icc μ hμ lam hlam v Y hY hYne
    (hv.mono (Set.prod_mono (Set.subset_univ _) le_rfl)) (fun y _ => hvmono y)
    (fun x => v x th - v x tl) ((hcx th hthI).sub (hcx tl htlI)).continuousOn ?_ ?_
  · intro x hx y hy hxy
    by_contra hne
    rcases hr.2.2.2 x hx y hy with h | h
    · have := key x hx y hy hne h; linarith
    · have := key y hy x hx (Ne.symm hne) h; linarith
  · intro y hy y' hy' hlt t ht t' ht' htt'
    have hne : y ≠ y' := by rintro rfl; exact lt_irrefl _ hlt
    rcases hr.2.2.2 y hy y' hy' with h | h
    · have := hsid y hy y' hy' h hne ht ht' htt'; linarith
    · have := key y' hy' y hy (Ne.symm hne) h; linarith

lemma cdc_dirac_val {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (v : X → ℝ → ℝ) (x : X) (t : ℝ) : lotteryValue v (Measure.dirac x) t = v x t := by
  unfold lotteryValue; rw [integral_dirac]

theorem solution {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (tl th : ℝ) (htl : tl < th) (v : X → ℝ → ℝ)
    (hv : ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th))
    (hvmono : ∀ x, MonotoneOn (v x) (Icc tl th))
    (Y : Set X) (hY : IsCompact Y) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (hsid : ∀ x ∈ Y, ∀ y ∈ Y, r x y → x ≠ y → StrictMonoOn (fun t => v y t - v x t) (Icc tl th))
    (A : Set (Measure X)) (hA : ∀ a ∈ A, IsLotteryOn Y a)
    (hAtot : ∀ a ∈ A, ∀ b ∈ A, stLE r Y a b ∨ stLE r Y b a)
    (T0 : Set ℝ) (hT0 : T0 ⊆ Icc tl th) (hT0d : ∀ t ∈ Icc tl th, ∀ ε > 0, ∃ s ∈ T0, |s - t| < ε)
    (hcov : ∀ x : X, ∀ t ∈ T0, ∃ a ∈ A, lotteryValue v a t = v x t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ v x s)
    (μ : Measure ℝ) (hμ : IsTypeDistribution (Icc tl th) μ) (hμ0 : μ (Icc tl th \ T0) = 0)
    (lam : ℝ → ℝ) (hlam : IsRedistributive (Icc tl th) μ lam) :
    OptimalMenu v (Icc tl th) univ μ lam Y := by
  obtain ⟨ms, hms, hopt⟩ := cdc_attain tl th htl v hv hvmono Y hY hYne r hr hsid μ hμ lam hlam
  refine ⟨ms, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hms
    exact ⟨h1, fun t ht => ⟨h2 t ht, trivial⟩, h3, h4⟩
  intro m' hm'
  obtain ⟨⟨hma, hmp, hmi, hmpi⟩, hran, hic, hir⟩ := hm'
  set m'' : Mech (Measure X) := ⟨fun t => Measure.dirac (m'.alloc t), m'.pay⟩ with hm''
  have hval : ∀ t, lotteryValue v (m''.alloc t) t = v (m'.alloc t) t := fun t =>
    cdc_dirac_val v _ t
  have hval2 : ∀ s t, lotteryValue v (m''.alloc s) t = v (m'.alloc s) t := fun s t =>
    cdc_dirac_val v _ t
  have hobj : objective (lotteryValue v) μ lam m'' = objective v μ lam m' := by
    unfold objective; congr 1; funext t; rw [hval t]
  have hsf : StochFeasible v (Icc tl th) univ μ m'' := by
    refine ⟨⟨Measure.measurable_dirac.comp hma, hmp, ?_, hmpi⟩, ?_, ?_, ?_⟩
    · simp_rw [hval]; exact hmi
    · intro t _; exact ⟨inferInstance, by simp⟩
    · intro t ht s hs; rw [hval2, hval2]; exact hic t ht s hs
    · intro t ht; rw [hval2]; exact hir t ht
  have hcovC : ∀ c ∈ {c : Measure X | ∃ x, c = Measure.dirac x}, ∀ t ∈ T0, ∃ a ∈ A,
      lotteryValue v a t = lotteryValue v c t ∧
      ∀ s ∈ Icc tl th, t ≤ s → lotteryValue v a s ≤ lotteryValue v c s := by
    rintro c ⟨x, rfl⟩ t ht
    obtain ⟨a, ha, h1, h2⟩ := hcov x t ht
    exact ⟨a, ha, by rw [h1, cdc_dirac_val], fun s hs hts => by rw [cdc_dirac_val]; exact h2 s hs hts⟩
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨mε, hmε, hle⟩ := approx_core tl th htl v hv hvmono Y hY hYne r hr hsid A hA hAtot T0 hT0
    hT0d {c | ∃ x, c = Measure.dirac x} hcovC μ hμ hμ0 lam hlam m'' hsf
    (fun t _ => ⟨m'.alloc t, rfl⟩) (ε / 2) (by linarith)
  have := hopt mε hmε
  rw [hobj] at hle
  linarith
