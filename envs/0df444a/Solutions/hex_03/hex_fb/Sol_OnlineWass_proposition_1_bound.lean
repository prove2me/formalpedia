-- Prove2me | solution 1 for OnlineWass.proposition_1_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:42:23.359265+00:00
-- url     : https://prove2.me/submissions/20b28c11-ae14-4bda-8827-e7e72ebc6a01
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan
import Definitions.hex_4b.hex_36.Def_OnlineWass_benchmarks
import Theorems.hex_ae.hex_69.Thm_OnlineWass_lemma_5
import Theorems.hex_8d.hex_dd.Thm_OnlineWass_exists_tieBreak
import Theorems.hex_98.hex_ef.Thm_OnlineWass_regret_wellDefined

open MeasureTheory

namespace OnlineWassPortProp1

open OnlineWass

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]; intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]; rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']; exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma continuous_h {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (p : Fin m → ℝ) (hp : 0 ≤ p) :
    Continuous (fun θ : Θ => h M p θ) := by
  set L : ℝ := 1 + ∑ i, p i
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ ∑ i, p i := Finset.sum_nonneg fun i _ => hp i
    linarith
  have hbdd : ∀ θ, BddAbove ((fun x => M.lagrangian p x θ) '' M.X) := fun θ => by
    refine ⟨1, ?_⟩; rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
    have hsnn : 0 ≤ ∑ i, p i * M.g x θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
    linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]
  have hlip : ∀ θ θ', |h M p θ - h M p θ'| ≤ L * dist θ θ' := fun θ θ' => by
    have hpt : ∀ x ∈ M.X, |M.lagrangian p x θ - M.lagrangian p x θ'| ≤ L * dist θ θ' := by
      intro x hx
      obtain ⟨hf, hg⟩ := dist_f_g_le M hA hρ hx θ θ'
      have hdiff : M.lagrangian p x θ - M.lagrangian p x θ' =
          (M.f x θ - M.f x θ') - ∑ i, p i * (M.g x θ i - M.g x θ' i) := by
        unfold Model.lagrangian; rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hdiff]
      calc |(M.f x θ - M.f x θ') - ∑ i, p i * (M.g x θ i - M.g x θ' i)|
          ≤ |M.f x θ - M.f x θ'| + |∑ i, p i * (M.g x θ i - M.g x θ' i)| := abs_sub _ _
        _ ≤ dist θ θ' + ∑ i, |p i * (M.g x θ i - M.g x θ' i)| :=
            add_le_add hf (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ dist θ θ' + ∑ i, p i * dist θ θ' :=
            add_le_add le_rfl (Finset.sum_le_sum fun i _ => by
              rw [abs_mul, abs_of_nonneg (hp i)]; exact mul_le_mul_of_nonneg_left (hg i) (hp i))
        _ = L * dist θ θ' := by rw [← Finset.sum_mul]; dsimp [L]; ring
    have h1 : h M p θ ≤ h M p θ' + L * dist θ θ' := by
      unfold h; refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup (hbdd θ') ⟨x, hx, rfl⟩, (abs_le.mp (hpt x hx)).2]
    have h2 : h M p θ' ≤ h M p θ + L * dist θ θ' := by
      unfold h; refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; linarith [le_csSup (hbdd θ) ⟨x, hx, rfl⟩, (abs_le.mp (hpt x hx)).1]
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  rw [Metric.continuous_iff]; intro θ ε hε
  refine ⟨ε / (L + 1), by positivity, fun θ' hlt => ?_⟩
  rw [Real.dist_eq]
  calc |h M p θ' - h M p θ| ≤ L * dist θ' θ := hlip θ' θ
    _ ≤ (L + 1) * dist θ' θ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma abs_h_le_one {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (hp : 0 ≤ p) (θ : Θ) :
    |h M p θ| ≤ 1 := by
  have hbdd : BddAbove ((fun x => M.lagrangian p x θ) '' M.X) := by
    refine ⟨1, ?_⟩; rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
    have hsnn : 0 ≤ ∑ i, p i * M.g x θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
    linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]
  rw [abs_le]; constructor
  · have h0 : M.lagrangian p 0 θ ≤ h M p θ := le_csSup hbdd ⟨0, hA.zero_mem, rfl⟩
    have h0_eq : M.lagrangian p 0 θ = M.f 0 θ := by simp [Model.lagrangian, hA.g_zero]
    linarith [(abs_le.mp (hA.abs_f_le 0 hA.zero_mem θ)).1]
  · unfold h; refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; unfold Model.lagrangian
    have hsnn : 0 ≤ ∑ i, p i * M.g x θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
    linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]

private lemma expected_weak_duality {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (hT : 0 < T)
    (c : Fin m → ℝ) (hc : 0 ≤ c) (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (p : Fin m → ℝ) (hp : 0 ≤ p) :
    (∀ H : Fin T → Θ, offlineValue M c H ≤ ∑ i, p i * c i + ∑ t, h M p (H t)) ∧
      ∫ H, offlineValue M c H ∂Measure.pi P ≤ dual M c P p := by
  have hpath : ∀ H : Fin T → Θ, offlineValue M c H ≤ ∑ i, p i * c i + ∑ t, h M p (H t) := by
    intro H
    unfold offlineValue
    refine csSup_le ⟨_, 0, fun _ => hA.zero_mem, fun i => by simp [hA.g_zero]; exact hc i, rfl⟩ ?_
    rintro _ ⟨x, hxX, hxg, rfl⟩
    have hbdd_t : ∀ t : Fin T, BddAbove ((fun y => M.lagrangian p y (H t)) '' M.X) := fun t => by
      refine ⟨1, ?_⟩; rintro _ ⟨y, hy, rfl⟩; unfold Model.lagrangian
      have hsnn : 0 ≤ ∑ i, p i * M.g y (H t) i :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg y hy (H t) i)
      linarith [(abs_le.mp (hA.abs_f_le y hy (H t))).2]
    have hlag_le : ∀ t : Fin T, M.lagrangian p (x t) (H t) ≤ h M p (H t) := fun t =>
      le_csSup (hbdd_t t) ⟨x t, hxX t, rfl⟩
    have hslack_nn : 0 ≤ ∑ i, p i * (c i - ∑ t, M.g (x t) (H t) i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sub_nonneg.mpr (hxg i))
    have hident : ∑ t, M.f (x t) (H t) + ∑ i, p i * (c i - ∑ t, M.g (x t) (H t) i) =
        ∑ i, p i * c i + ∑ t, M.lagrangian p (x t) (H t) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Model.lagrangian]
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))), Finset.sum_sub_distrib]
      ring
    have hsum_lag : ∑ t, M.lagrangian p (x t) (H t) ≤ ∑ t, h M p (H t) :=
      Finset.sum_le_sum fun t _ => hlag_le t
    linarith
  refine ⟨hpath, ?_⟩
  obtain ⟨sel, hsel⟩ := exists_tieBreak M hA hρ
  have hint_off := (regret_wellDefined M hA hρ hT c hc (fun _ _ => 0) sel hsel P).1
  have hcont_h := continuous_h M hA hρ p hp
  have hint_ht : ∀ t : Fin T, Integrable (fun H : Fin T → Θ => h M p (H t)) (Measure.pi P) := fun t =>
    Integrable.of_bound (hcont_h.measurable.comp (measurable_pi_apply t)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun H => by
        rw [Real.norm_eq_abs]; exact abs_h_le_one M hA p hp (H t))
  have hint_rhs : Integrable (fun H : Fin T → Θ => ∑ i, p i * c i + ∑ t, h M p (H t)) (Measure.pi P) :=
    (integrable_const _).add (integrable_finsetSum _ fun t _ => hint_ht t)
  have hle := integral_mono hint_off hint_rhs hpath
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun t _ => hint_ht t),
      integral_const, smul_eq_mul,
      integral_finsetSum _ fun t _ => hint_ht t] at hle
  have hmeas_one : (Measure.pi P).real Set.univ = 1 := by simp [Measure.real]
  rw [hmeas_one, one_mul] at hle
  have hmarg : ∀ t : Fin T, ∫ H, h M p (H t) ∂Measure.pi P = LQ M (P t) p := fun t => by
    unfold LQ
    have hmap : (Measure.pi P).map (fun H : Fin T → Θ => H t) = P t :=
      MeasureTheory.measurePreserving_eval P t |>.map_eq
    rw [← hmap, integral_map (measurable_pi_apply t).aemeasurable hcont_h.aestronglyMeasurable]
  simp_rw [hmarg] at hle
  exact hle

end OnlineWassPortProp1

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (hT : 0 < T)
    (c : Fin m → ℝ) (hc : 0 ≤ c)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (p : Fin m → ℝ) (hp : 0 ≤ p) :
    (∀ H : Fin T → Θ, offlineValue M c H ≤ ∑ i, p i * c i + ∑ t, h M p (H t)) ∧
      ∫ H, offlineValue M c H ∂Measure.pi P ≤ dual M c P p ∧
      (∀ (pstar : Fin m → ℝ) (xstar : Θ → Fin k → ℝ), 0 ≤ pstar → Measurable xstar →
        (∀ θ, xstar θ ∈ M.X) →
        (∀ θ, IsMaxOn (fun x => M.lagrangian pstar x θ) M.X (xstar θ)) →
        ∀ (t : Fin T) (p' : Fin m → ℝ), 0 ≤ p' →
          ∑ i, gammaHat M P xstar t i * pstar i + LQ M (P t) pstar ≤
            ∑ i, gammaHat M P xstar t i * p' i + LQ M (P t) p') ∧
      (∀ (pstar : Fin m → ℝ) (xstar : Θ → Fin k → ℝ), IsFluidPlan M c P pstar xstar →
        ∀ ps : Fin T → Fin m → ℝ, (∀ t, 0 ≤ ps t) →
          ∫ H, offlineValue M c H ∂Measure.pi P ≤
            ∑ t, (∑ i, gammaHat M P xstar t i * ps t i + LQ M (P t) (ps t))) := by
  obtain ⟨h1, h2⟩ := OnlineWassPortProp1.expected_weak_duality M hA hρ hT c hc P p hp
  refine ⟨h1, h2, fun pstar xstar hpstar hmeas hmem hmax =>
    (lemma_5 M hA hρ hT c P pstar xstar).1 hpstar hmeas hmem hmax, ?_⟩
  intro pstar xstar hplan ps hps
  have hwd := (OnlineWassPortProp1.expected_weak_duality M hA hρ hT c hc P pstar hplan.phat_nonneg).2
  have h5 := lemma_5 M hA hρ hT c P pstar xstar
  have hdecomp := (h5.2 hplan).1
  have hper_t : ∑ t, (∑ i, gammaHat M P xstar t i * pstar i + LQ M (P t) pstar) ≤
      ∑ t, (∑ i, gammaHat M P xstar t i * ps t i + LQ M (P t) (ps t)) :=
    Finset.sum_le_sum fun t _ =>
      h5.1 hplan.phat_nonneg hplan.measurable_xhat hplan.xhat_mem hplan.isMaxOn t (ps t) (hps t)
  linarith
