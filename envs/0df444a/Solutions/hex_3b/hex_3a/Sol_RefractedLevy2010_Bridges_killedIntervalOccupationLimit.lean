-- Prove2me | solution 1 for RefractedLevy2010.Bridges.killedIntervalOccupationLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:38:35.445405+00:00
-- url     : https://prove2.me/submissions/41389791-ad89-4852-bf4a-693412fb4e42

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Regular U)
    (Un : ℕ → ℝ≥0 → Ω → ℝ) (hUn : ∀ n, Regular (Un n))
    (hlim : UniformOnCompacts P Un U)
    (T : Ω → ℝ≥0∞) (Tn : ℕ → Ω → ℝ≥0∞)
    (hT : Measurable T) (hTn : ∀ n, Measurable (Tn n))
    (hClock : ∀ᵐ w ∂P, Tendsto (fun n => Tn n w) atTop (𝓝 (T w)))
    (q l u : ℝ) (hq : 0 < q)
    (hl : NoOccupationAtom P U l) (hu : NoOccupationAtom P U u) :
    Tendsto (fun n => occupation P (Un n) q (Tn n) (Icc l u)) atTop
      (𝓝 (occupation P U q T (Icc l u))) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let g : Ω × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-q*z.2))
  let f (V : ℝ≥0 → Ω → ℝ) (S : Ω → ℝ≥0∞) (z : Ω × ℝ) : ℝ≥0∞ :=
    if V z.2.toNNReal z.1 ∈ Icc l u ∧ ENNReal.ofReal z.2 < S z.1 then g z else 0
  have hVm (V : ℝ≥0 → Ω → ℝ) (hV : Regular V) :
      Measurable (fun z : Ω × ℝ => V z.2.toNNReal z.1) :=
    hV.1.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hg : Measurable g := (measurable_const.mul measurable_snd).exp.ennreal_ofReal
  have hfm (V : ℝ≥0 → Ω → ℝ) (hV : Regular V) (S : Ω → ℝ≥0∞) (hS : Measurable S) :
      Measurable (f V S) :=
    hg.ite ((measurableSet_Icc.preimage (hVm V hV)).inter
      (measurableSet_lt measurable_snd.ennreal_ofReal (hS.comp measurable_fst))) measurable_const
  have hEq (V : ℝ≥0 → Ω → ℝ) (hV : Regular V) (S : Ω → ℝ≥0∞) (hS : Measurable S) :
      occupation P V q S (Icc l u) = ∫⁻ z, f V S z ∂P.prod μ := by
    rw [MeasureTheory.lintegral_prod _ (hfm V hV S hS).aemeasurable]
    unfold occupation
    apply lintegral_congr
    intro w
    apply lintegral_congr
    intro t
    dsimp only [f,g]
    split_ifs <;> rfl
  simp_rw [hEq U hU T hT, show ∀ n, occupation P (Un n) q (Tn n) (Icc l u) =
    ∫⁻ z, f (Un n) (Tn n) z ∂P.prod μ from fun n => hEq _ (hUn n) _ (hTn n)]
  apply tendsto_lintegral_of_dominated_convergence g (fun n => hfm _ (hUn n) _ (hTn n))
  · exact fun n => Eventually.of_forall fun z => by dsimp [f]; split_ifs <;> simp
  · have hI : Integrable (fun t : ℝ => Real.exp (-q*t)) μ :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) 0
    rw [MeasureTheory.lintegral_prod _ hg.aemeasurable]
    change (∫⁻ _ : Ω, (∫⁻ t, ENNReal.ofReal (Real.exp (-q*t)) ∂μ) ∂P) ≠ ⊤
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    simp
  · refine (Measure.ae_prod_iff_ae_ae
      (measurableSet_tendsto_fun (fun n => hfm _ (hUn n) _ (hTn n)) (hfm U hU T hT))).mpr ?_
    have atom (a : ℝ) (ha : NoOccupationAtom P U a) :
        ∀ᵐ w ∂P, ∀ᵐ t ∂μ, U t.toNNReal w ≠ a := by
      have hh : ∀ᵐ t ∂μ, ∀ᵐ w ∂P, U t.toNNReal w ≠ a :=
        ha.mono fun t ht => ae_iff.mpr (by simpa only [not_ne_iff] using ht)
      exact (Measure.ae_ae_comm (measurableSet_eq_fun (hVm U hU) measurable_const).compl).mpr hh
    have H : ∀ᵐ w ∂P, ∀ k : ℕ, ∀ ε > (0 : ℝ), ∃ N : ℕ,
        ∀ n ≥ N, ∀ t ≤ (k : ℝ≥0), |Un n t w - U t w| < ε :=
      ae_all_iff.mpr fun k => hlim (k : ℝ≥0)
    filter_upwards [H,atom l hl,atom u hu,hClock] with w hw hLeft hRight hC
    have hEqClock : ∀ᵐ t ∂μ, ENNReal.ofReal t ≠ T w := by
      have H₁ : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
      have H₂ : ∀ᵐ t ∂μ, t ≠ (T w).toReal := by
        apply ae_iff.mpr
        simpa only [not_ne_iff, setOf_eq_eq_singleton] using
          (measure_singleton ((T w).toReal) : μ {(T w).toReal} = 0)
      filter_upwards [H₁,H₂] with t ht ht'
      exact fun he => ht' (by rw [← he,ENNReal.toReal_ofReal ht.le])
    filter_upwards [hLeft,hRight,hEqClock] with t htL htR htC
    have hT : Tendsto (fun n => Un n t.toNNReal w) atTop (𝓝 (U t.toNNReal w)) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨k,hk⟩ := exists_nat_ge t.toNNReal
      obtain ⟨N,hN⟩ := hw k ε hε
      exact eventually_atTop.mpr ⟨N,fun n hn => by rw [Real.dist_eq]; exact hN n hn _ hk⟩
    have hGuard : ∀ᶠ n in atTop,
        (ENNReal.ofReal t < Tn n w) ↔ (ENNReal.ofReal t < T w) := by
      rcases lt_or_gt_of_ne htC with h | h
      · exact ((tendsto_order.mp hC).1 _ h).mono (fun _ h' => iff_of_true h' h)
      · exact ((tendsto_order.mp hC).2 _ h).mono (fun _ h' => iff_of_false h'.not_gt h.not_gt)
    refine tendsto_const_nhds.congr' ?_
    suffices H : ∀ᶠ n in atTop,
        (Un n t.toNNReal w ∈ Icc l u) ↔ U t.toNNReal w ∈ Icc l u by
      filter_upwards [H,hGuard] with n hn hc
      simp only [f,hn,hc]
    by_cases hmem : U t.toNNReal w ∈ Icc l u
    · have hhL : l < U t.toNNReal w := lt_of_le_of_ne hmem.1 htL.symm
      have hhR : U t.toNNReal w < u := lt_of_le_of_ne hmem.2 htR
      have hp := ((tendsto_order.mp hT).1 l hhL).and ((tendsto_order.mp hT).2 u hhR)
      exact hp.mono fun _ hn => iff_of_true ⟨hn.1.le,hn.2.le⟩ hmem
    · have hr : U t.toNNReal w < l ∨ u < U t.toNNReal w := by
        by_contra! hh
        exact hmem ⟨hh.1,hh.2⟩
      rcases hr with h | h
      · exact ((tendsto_order.mp hT).2 l h).mono fun _ hn =>
          iff_of_false (fun Hn => hn.not_ge Hn.1) hmem
      · exact ((tendsto_order.mp hT).1 u h).mono fun _ hn =>
          iff_of_false (fun Hn => hn.not_ge Hn.2) hmem
