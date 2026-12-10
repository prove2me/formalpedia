-- Prove2me | solution 1 for OnlineWass.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:37:40.482986+00:00
-- url     : https://prove2.me/submissions/366f9540-9142-4c9e-8d00-701e8c4da4dc

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_ef.hex_88.Def_OnlineWass_wasserstein
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual

open MeasureTheory

namespace OnlineWassPortLem3

open OnlineWass

private lemma dist_f_g_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : Fin k → ℝ} (hx : x ∈ M.X) (θ θ' : Θ) :
    |M.f x θ - M.f x θ'| ≤ dist θ θ' ∧ ∀ i : Fin m, |M.g x θ i - M.g x θ' i| ≤ dist θ θ' := by
  have hbdd : BddAbove ((fun y => ‖((M.f y θ, M.g y θ) : ℝ × (Fin m → ℝ)) - (M.f y θ', M.g y θ')‖) '' M.X) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [Prod.norm_def, max_le_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Real.norm_eq_abs]
      linarith [abs_sub (M.f y θ) (M.f y θ'), hA.abs_f_le y hy θ, hA.abs_f_le y hy θ']
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      simp only [Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs]
      rw [abs_le]
      constructor <;> linarith [hA.g_nonneg y hy θ i, hA.g_le_one y hy θ i, hA.g_nonneg y hy θ' i, hA.g_le_one y hy θ' i]
  have hle : ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖ ≤ dist θ θ' := by
    rw [hρ θ θ']
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  rw [Prod.norm_def, max_le_iff] at hle
  refine ⟨by simpa [Real.norm_eq_abs] using hle.1, fun i => ?_⟩
  have hi := (norm_le_pi_norm (M.g x θ - M.g x θ') i).trans hle.2
  simpa [Real.norm_eq_abs] using hi

private lemma lagrangian_bddAbove {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) (p : Fin m → ℝ) (hp : 0 ≤ p) (θ : Θ) :
    BddAbove ((fun x => M.lagrangian p x θ) '' M.X) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  unfold Model.lagrangian
  have hsum_nn : 0 ≤ ∑ i, p i * M.g x θ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (hA.g_nonneg x hx θ i)
  have hf1 : M.f x θ ≤ 1 := (abs_le.mp (hA.abs_f_le x hx θ)).2
  linarith

private lemma abs_h_sub_le {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {pbar : ℝ} (_hpbar : 0 < pbar) {p : Fin m → ℝ}
    (hp : p ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => pbar)) (θ θ' : Θ) :
    |h M p θ - h M p θ'| ≤ max 1 pbar * ((m : ℝ) + 1) * dist θ θ' := by
  set L : ℝ := max 1 pbar * ((m : ℝ) + 1)
  have hL_ge : 1 + ∑ i : Fin m, p i ≤ L := by
    have hsum : ∑ i : Fin m, p i ≤ (m : ℝ) * pbar := by
      calc ∑ i : Fin m, p i ≤ ∑ _i : Fin m, pbar := Finset.sum_le_sum fun i _ => hp.2 i
        _ = (m : ℝ) * pbar := by simp
    have h1 : (1 : ℝ) ≤ max 1 pbar := le_max_left 1 pbar
    have h2 : pbar ≤ max 1 pbar := le_max_right 1 pbar
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    dsimp [L]; nlinarith
  have hpoint : ∀ x ∈ M.X, |M.lagrangian p x θ - M.lagrangian p x θ'| ≤ L * dist θ θ' := by
    intro x hx
    obtain ⟨hf, hg⟩ := dist_f_g_le M hA hρ hx θ θ'
    have hdiff : M.lagrangian p x θ - M.lagrangian p x θ' =
        (M.f x θ - M.f x θ') - ∑ i, p i * (M.g x θ i - M.g x θ' i) := by
      unfold Model.lagrangian
      rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    calc |(M.f x θ - M.f x θ') - ∑ i, p i * (M.g x θ i - M.g x θ' i)|
        ≤ |M.f x θ - M.f x θ'| + |∑ i, p i * (M.g x θ i - M.g x θ' i)| := abs_sub _ _
      _ ≤ dist θ θ' + ∑ i, |p i * (M.g x θ i - M.g x θ' i)| :=
          add_le_add hf (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ dist θ θ' + ∑ i, p i * dist θ θ' :=
          add_le_add le_rfl (Finset.sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (hp.1 i)]
            exact mul_le_mul_of_nonneg_left (hg i) (hp.1 i))
      _ = (1 + ∑ i, p i) * dist θ θ' := by rw [← Finset.sum_mul]; ring
      _ ≤ L * dist θ θ' := mul_le_mul_of_nonneg_right hL_ge dist_nonneg
  have h1 : h M p θ ≤ h M p θ' + L * dist θ θ' := by
    unfold h
    refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : M.lagrangian p x θ' ≤ sSup ((fun y => M.lagrangian p y θ') '' M.X) :=
      le_csSup (lagrangian_bddAbove M hA p hp.1 θ') ⟨x, hx, rfl⟩
    linarith [(abs_le.mp (hpoint x hx)).2]
  have h2 : h M p θ' ≤ h M p θ + L * dist θ θ' := by
    unfold h
    refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hle : M.lagrangian p x θ ≤ sSup ((fun y => M.lagrangian p y θ) '' M.X) :=
      le_csSup (lagrangian_bddAbove M hA p hp.1 θ) ⟨x, hx, rfl⟩
    linarith [(abs_le.mp (hpoint x hx)).1]
  rw [abs_le]; constructor <;> linarith

private lemma abs_h_le {k m : ℕ} {Θ : Type*}
    (M : Model k m Θ) (hA : Assumption1ab M) {pbar : ℝ} (hpbar : 0 < pbar)
    {p : Fin m → ℝ} (hp : p ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => pbar)) (θ : Θ) :
    |h M p θ| ≤ 1 + (m : ℝ) * pbar := by
  have hup : h M p θ ≤ 1 := by
    unfold h
    refine csSup_le ⟨_, ⟨0, hA.zero_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    unfold Model.lagrangian
    have hsum_nn : 0 ≤ ∑ i, p i * M.g x θ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hA.g_nonneg x hx θ i)
    linarith [(abs_le.mp (hA.abs_f_le x hx θ)).2]
  have hlo : -(1 + (m : ℝ) * pbar) ≤ h M p θ := by
    have h0 : M.lagrangian p 0 θ ≤ h M p θ :=
      le_csSup (lagrangian_bddAbove M hA p hp.1 θ) ⟨0, hA.zero_mem, rfl⟩
    have h0_eq : M.lagrangian p 0 θ = M.f 0 θ := by simp [Model.lagrangian, hA.g_zero]
    have hf0 : -1 ≤ M.f 0 θ := (abs_le.mp (hA.abs_f_le 0 hA.zero_mem θ)).1
    have hmp : 0 ≤ (m : ℝ) * pbar := by positivity
    linarith
  rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ (m : ℝ) * pbar by positivity]

private lemma secondCountable_of_distEqRho {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    SecondCountableTopology Θ := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.mp hA.isCompact_X
  let Φ : Θ → C(M.X, ℝ × (Fin m → ℝ)) := fun θ =>
    ⟨fun x => (M.f x.1 θ, M.g x.1 θ),
      ((hA.continuousOn_f θ).domRestrict).prodMk (continuous_pi fun i => (hA.continuousOn_g θ i).domRestrict)⟩
  have hIso : Isometry Φ := by
    rw [isometry_iff_dist_eq]
    intro θ θ'
    rw [ContinuousMap.dist_eq_iSup, hρ θ θ']
    have hEq : Set.range (fun x : M.X => dist (Φ θ x) (Φ θ' x)) =
        (fun x => ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖) '' M.X := by
      ext r
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by dsimp only; rw [dist_eq_norm]; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by dsimp only; rw [dist_eq_norm]; rfl⟩
    rw [← hEq, sSup_range]
  exact hIso.isUniformInducing.isInducing.secondCountableTopology

end OnlineWassPortLem3

open OnlineWass

theorem solution {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (pbar : ℝ) (hpbar : 0 < pbar) (p : Fin m → ℝ) (hp : p ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => pbar)) :
    ENNReal.ofReal |LQ M Q₁ p - LQ M Q₂ p| ≤
      ENNReal.ofReal (max 1 pbar * ((m : ℝ) + 1)) * wasserstein Q₁ Q₂ := by
  have : SecondCountableTopology Θ := OnlineWassPortLem3.secondCountable_of_distEqRho M hA hρ
  set L : ℝ := max 1 pbar * ((m : ℝ) + 1)
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hL_nn : 0 ≤ L := hL_pos.le
  have hL_ne0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.mpr hL_pos).ne'
  have hL_neTop : ENNReal.ofReal L ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcont : Continuous (fun θ : Θ => h M p θ) := by
    rw [Metric.continuous_iff]
    intro θ ε hε
    refine ⟨ε / (L + 1), by positivity, fun θ' hlt => ?_⟩
    rw [Real.dist_eq]
    calc |h M p θ' - h M p θ|
        ≤ L * dist θ' θ := OnlineWassPortLem3.abs_h_sub_le M hA hρ hpbar hp θ' θ
      _ ≤ (L + 1) * dist θ' θ := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hlt (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [mul_comm, ← ENNReal.div_le_iff hL_ne0 hL_neTop]
  unfold wasserstein
  refine le_iInf fun π => le_iInf fun hπ => ?_
  rw [ENNReal.div_le_iff hL_ne0 hL_neTop, mul_comm]
  rcases hπ with ⟨hprob, hfst, hsnd⟩
  have hint1 : Integrable (fun z : Θ × Θ => h M p z.1) π :=
    Integrable.of_bound (hcont.comp continuous_fst).measurable.aestronglyMeasurable (1 + (m : ℝ) * pbar)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact OnlineWassPortLem3.abs_h_le M hA hpbar hp z.1)
  have hint2 : Integrable (fun z : Θ × Θ => h M p z.2) π :=
    Integrable.of_bound (hcont.comp continuous_snd).measurable.aestronglyMeasurable (1 + (m : ℝ) * pbar)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact OnlineWassPortLem3.abs_h_le M hA hpbar hp z.2)
  have hQ1 : LQ M Q₁ p = ∫ z : Θ × Θ, h M p z.1 ∂π := by
    unfold LQ; rw [← hfst, integral_map measurable_fst.aemeasurable hcont.aestronglyMeasurable]
  have hQ2 : LQ M Q₂ p = ∫ z : Θ × Θ, h M p z.2 ∂π := by
    unfold LQ; rw [← hsnd, integral_map measurable_snd.aemeasurable hcont.aestronglyMeasurable]
  have hdiff_eq : LQ M Q₁ p - LQ M Q₂ p = ∫ z : Θ × Θ, (h M p z.1 - h M p z.2) ∂π := by
    rw [hQ1, hQ2, ← integral_sub hint1 hint2]
  have hle_abs : |LQ M Q₁ p - LQ M Q₂ p| ≤ ∫ z : Θ × Θ, |h M p z.1 - h M p z.2| ∂π := by
    rw [hdiff_eq]
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun z : Θ × Θ => h M p z.1 - h M p z.2)
  have hofReal_eq : ENNReal.ofReal (∫ z : Θ × Θ, |h M p z.1 - h M p z.2| ∂π) =
      ∫⁻ z : Θ × Θ, ENNReal.ofReal |h M p z.1 - h M p z.2| ∂π :=
    ofReal_integral_eq_lintegral_ofReal (hint1.sub hint2).abs (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  calc ENNReal.ofReal |LQ M Q₁ p - LQ M Q₂ p|
      ≤ ENNReal.ofReal (∫ z : Θ × Θ, |h M p z.1 - h M p z.2| ∂π) := ENNReal.ofReal_le_ofReal hle_abs
    _ = ∫⁻ z : Θ × Θ, ENNReal.ofReal |h M p z.1 - h M p z.2| ∂π := hofReal_eq
    _ ≤ ∫⁻ z : Θ × Θ, ENNReal.ofReal L * edist z.1 z.2 ∂π := by
        refine lintegral_mono fun z => ?_
        have hlip := OnlineWassPortLem3.abs_h_sub_le M hA hρ hpbar hp z.1 z.2
        rw [edist_dist, ← ENNReal.ofReal_mul hL_nn]
        exact ENNReal.ofReal_le_ofReal hlip
    _ = ENNReal.ofReal L * ∫⁻ z : Θ × Θ, edist z.1 z.2 ∂π :=
        lintegral_const_mul _ (continuous_edist.measurable)
