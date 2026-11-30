-- Prove2me | solution 1 for Kyprianou.Ch06.finiteFamilyDiagonalRewardConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:24:11.063137+00:00
-- url     : https://prove2.me/submissions/f50b44bf-9c98-4ee3-8ce9-4f4d8b855950

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false

/-- A common diagonal and subsequence gives simultaneous almost-sure convergence
for a finite family of clipped reward approximants with vanishing variance. -/
theorem solution {Omega I : Type} [MeasurableSpace Omega] [Fintype I]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (f Y : I → ℕ → ℕ → Omega → ℝ) (g : I → Omega → ℝ)
    (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (nhds 0))
    (C : I → ℝ)
    (hY : ∀ i n k, AEStronglyMeasurable (Y i n k) P)
    (hlim : ∀ i n, ∀ᵐ w ∂P, Tendsto (fun k => Y i n k w) atTop (nhds (g i w)))
    (hSq : ∀ i n k, Integrable (fun w => (f i n k w-Y i n k w)^2) P)
    (hVar : ∀ i n k, (∫ w, (f i n k w-Y i n k w)^2 ∂P) ≤ a n*C i) :
    ∃ K ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ w ∂P, ∀ i, Tendsto (fun n => f i (ns n) (K (ns n)) w) atTop (nhds (g i w)) := by
  classical
  have transfer
    (f Y : ℕ → Omega → ℝ) (g : Omega → ℝ)
    (hYlim : TendstoInMeasure P Y atTop g)
    (hSq : ∀ n, Integrable (fun w => (f n w - Y n w)^2) P)
    (hVar : Tendsto (fun n => ∫ w, (f n w-Y n w)^2 ∂P) atTop (nhds 0)) :
    TendstoInMeasure P f atTop g := by
    have hlimY := tendstoInMeasure_iff_measureReal_norm.mp hYlim
    have hF : TendstoInMeasure P f atTop g := by
      apply tendstoInMeasure_iff_measureReal_norm.mpr
      intro eps heps
      let a := eps/2
      have ha : 0 < a := by dsimp [a]; positivity
      have ha2 : 0 < a^2 := by positivity
      let A (n : ℕ) := {w | a ≤ ‖f n w-Y n w‖}
      let B (n : ℕ) := {w | a ≤ ‖Y n w-g w‖}
      let C (n : ℕ) := {w | eps ≤ ‖f n w-g w‖}
      have hC (n : ℕ) : C n ⊆ A n ∪ B n := by
        intro w hw
        by_contra! hn
        change eps ≤ ‖f n w-g w‖ at hw
        rw [Real.norm_eq_abs] at hw
        have hn' : ¬ (a ≤ |f n w-Y n w| ∨ a ≤ |Y n w-g w|) := by
          simpa [A,B,Real.norm_eq_abs] using hn
        have htri := abs_sub_le (f n w) (Y n w) (g w)
        push Not at hn'
        dsimp [a] at hn'
        linarith [hn'.1,hn'.2]
      have hcheb (n : ℕ) : P.real (A n) ≤ (∫ w, (f n w-Y n w)^2 ∂P)/(a^2) := by
        let J (w : Omega) := ENNReal.ofReal ((f n w-Y n w)^2)
        have hJ : AEMeasurable J P := (hSq n).aemeasurable.ennreal_ofReal
        have hfin : (∫⁻ w, J w ∂P) < ⊤ := by
          have h := (hSq n).2
          change (∫⁻ w, ‖(f n w-Y n w)^2‖ₑ ∂P) < ⊤ at h
          have he : (∫⁻ w, J w ∂P) = ∫⁻ w, ‖(f n w-Y n w)^2‖ₑ ∂P := by
            apply lintegral_congr
            intro w
            rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg (sq_nonneg (f n w-Y n w))]
          rw [he]
          exact h
        have hsub : A n ⊆ {w | ENNReal.ofReal (a^2) ≤ J w} := by
          intro w hw
          change a ≤ ‖f n w-Y n w‖ at hw
          rw [Real.norm_eq_abs] at hw
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_abs (f n w-Y n w),mul_nonneg (sub_nonneg.mpr hw)
            (add_nonneg ha.le (abs_nonneg (f n w-Y n w)))]
        have hm := (measure_mono hsub).trans (meas_ge_le_lintegral_div hJ
          (ne_of_gt (ENNReal.ofReal_pos.mpr ha2)) ENNReal.ofReal_ne_top)
        have h := ENNReal.toReal_mono (ne_of_lt (ENNReal.div_lt_top hfin.ne
          (ne_of_gt (ENNReal.ofReal_pos.mpr ha2)))) hm
        rw [ENNReal.toReal_div,ENNReal.toReal_ofReal ha2.le] at h
        have hi := integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun w => sq_nonneg (f n w-Y n w)) (hSq n).aestronglyMeasurable
        exact h.trans_eq (congrArg (fun x : ℝ => x/a^2) hi.symm)
      have hA : Tendsto (fun n => P.real (A n)) atTop (nhds 0) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hVar.div_const (a^2))
        · intro n; exact ENNReal.toReal_nonneg
        · exact hcheb
      have hB : Tendsto (fun n => P.real (B n)) atTop (nhds 0) := hlimY a ha
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun n => P.real (A n)+P.real (B n)) atTop (nhds 0) from by
          simpa using hA.add hB)
      · intro n; exact ENNReal.toReal_nonneg
      · intro n
        have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
          ⟨measure_ne_top P _,measure_ne_top P _⟩) ((measure_mono (hC n)).trans (measure_union_le _ _))
        rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h
        exact h
    exact hF
  have hex (n : ℕ) : ∃ k : ℕ, ∀ i, P.real {w | a n ≤ ‖Y i n k w-g i w‖} < a n := by
    have he : ∀ᶠ k : ℕ in atTop, ∀ i, P.real {w | a n ≤ ‖Y i n k w-g i w‖} < a n := by
      apply Filter.eventually_all.mpr
      intro i
      have hh := tendstoInMeasure_iff_measureReal_norm.mp
        (tendstoInMeasure_of_tendsto_ae (hY i n) (hlim i n)) (a n) (ha n)
      exact hh (eventually_lt_nhds (ha n))
    exact he.exists
  choose K hK using hex
  have hQ (i : I) : TendstoInMeasure P (fun n => Y i n (K n)) atTop (g i) := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro eps heps
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    · exact Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)
    · filter_upwards [hzero (eventually_lt_nhds heps)] with n hn
      change P.real {w | eps ≤ ‖Y i n (K n) w-g i w‖} ≤ a n
      apply le_trans _ (hK n i).le
      apply ENNReal.toReal_mono (measure_ne_top P _)
      apply measure_mono
      intro w hw
      change a n < eps at hn
      change eps ≤ ‖Y i n (K n) w-g i w‖ at hw
      exact hn.le.trans hw
  have hF (i : I) : TendstoInMeasure P (fun n => f i n (K n)) atTop (g i) := by
    apply transfer _ _ _ (hQ i) (fun n => hSq i n (K n))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun n => a n*C i) atTop (nhds 0) from by
        simpa using hzero.mul_const (C i))
    · intro n; exact integral_nonneg fun w => sq_nonneg _
    · intro n; exact hVar i n (K n)
  have hs (S : Finset I) : ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ w ∂P, ∀ i ∈ S, Tendsto (fun n => f i (ns n) (K (ns n)) w) atTop (nhds (g i w)) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨id,strictMono_id,Eventually.of_forall (fun w i hi => False.elim (by simp at hi))⟩
    | insert i S hi ih =>
      obtain ⟨ns,hm,hAE⟩ := ih
      obtain ⟨ts,ht,hT⟩ := ((hF i).comp hm.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨ns ∘ ts,hm.comp ht,?_⟩
      filter_upwards [hAE,hT] with w hw htw
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact htw
      · exact (hw j hj).comp ht.tendsto_atTop
  obtain ⟨ns,hn,hAE⟩ := hs Finset.univ
  exact ⟨K,ns,hn,hAE.mono (fun w hw i => hw i (Finset.mem_univ i))⟩
