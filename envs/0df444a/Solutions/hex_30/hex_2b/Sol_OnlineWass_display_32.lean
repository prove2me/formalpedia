-- Prove2me | solution 1 for OnlineWass.display_32
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T04:52:35.455378+00:00
-- url     : https://prove2.me/submissions/06c4355e-447f-4547-94f6-0a65bb7491ec

import Mathlib
import Definitions.hex_33.hex_98.Def_OnlineWass_Model
import Definitions.hex_ef.hex_88.Def_OnlineWass_wasserstein
import Definitions.hex_f3.hex_d2.Def_OnlineWass_dual
import Definitions.hex_d7.hex_52.Def_OnlineWass_IsFluidPlan
import Definitions.hex_d8.hex_3f.Def_OnlineWass_igd
import Theorems.hex_22.hex_04.Thm_OnlineWass_plan_price_bound
import Theorems.hex_21.hex_7f.Thm_OnlineWass_lemma_3
import Theorems.hex_c9.hex_00.Thm_OnlineWass_lemma_4
import Theorems.hex_ae.hex_69.Thm_OnlineWass_lemma_5
import Theorems.hex_7b.hex_18.Thm_OnlineWass_one_step_dual

open MeasureTheory
open scoped ENNReal

namespace OnlineWassPortDisp32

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

private lemma secondCountable_of_distEqRho {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    SecondCountableTopology Θ := by
  have : CompactSpace M.X := isCompact_iff_compactSpace.mp hA.isCompact_X
  let Φ : Θ → C(M.X, ℝ × (Fin m → ℝ)) := fun θ =>
    ⟨fun x => (M.f x.1 θ, M.g x.1 θ),
      ((hA.continuousOn_f θ).domRestrict).prodMk (continuous_pi fun i => (hA.continuousOn_g θ i).domRestrict)⟩
  have hIso : Isometry Φ := by
    rw [isometry_iff_dist_eq]; intro θ θ'
    rw [ContinuousMap.dist_eq_iSup, hρ θ θ']
    have hEq : Set.range (fun x : M.X => dist (Φ θ x) (Φ θ' x)) =
        (fun x => ‖((M.f x θ, M.g x θ) : ℝ × (Fin m → ℝ)) - (M.f x θ', M.g x θ')‖) '' M.X := by
      ext r; constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by dsimp only; rw [dist_eq_norm]; rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by dsimp only; rw [dist_eq_norm]; rfl⟩
    rw [← hEq, sSup_range]
  exact hIso.isUniformInducing.isInducing.secondCountableTopology

private lemma continuous_f_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) :
    Continuous (fun z : M.X × Θ => M.f z.1.1 z.2) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_f θ) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.f y θ - M.f x θ| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.f y θ' - M.f y θ| < ε / 2 :=
    lt_of_le_of_lt (dist_f_g_le M hA hρ hy θ' θ).1 (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.f y θ' - M.f x θ| = |(M.f y θ' - M.f y θ) + (M.f y θ - M.f x θ)| := by ring_nf
    _ ≤ |M.f y θ' - M.f y θ| + |M.f y θ - M.f x θ| := abs_add_le _ _
    _ < ε := by linarith

private lemma continuous_g_comp {k m : ℕ} {Θ : Type*} [MetricSpace Θ]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M) (i : Fin m) :
    Continuous (fun z : M.X × Θ => M.g z.1.1 z.2 i) := by
  rw [Metric.continuous_iff]
  intro ⟨⟨x, hx⟩, θ⟩ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp (hA.continuousOn_g θ i) x hx (ε / 2) (by positivity)
  refine ⟨min δ (ε / 2), lt_min hδ_pos (by positivity), fun ⟨⟨y, hy⟩, θ'⟩ hlt => ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hlt
  have h1 : |M.g y θ i - M.g x θ i| < ε / 2 := by
    have := hδ y hy (lt_of_lt_of_le hlt.1 (min_le_left _ _))
    simpa [Real.dist_eq] using this
  have h2 : |M.g y θ' i - M.g y θ i| < ε / 2 :=
    lt_of_le_of_lt ((dist_f_g_le M hA hρ hy θ' θ).2 i) (lt_of_lt_of_le hlt.2 (min_le_right _ _))
  rw [Real.dist_eq]
  calc |M.g y θ' i - M.g x θ i| = |(M.g y θ' i - M.g y θ i) + (M.g y θ i - M.g x θ i)| := by ring_nf
    _ ≤ |M.g y θ' i - M.g y θ i| + |M.g y θ i - M.g x θ i| := abs_add_le _ _
    _ < ε := by linarith

private lemma price_nonneg {k m T : ℕ} {Θ : Type*} (M : Model k m Θ)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : ℕ) : 0 ≤ price M sel γ H t := by
  induction t with
  | zero => simp [price]
  | succ t ih =>
    intro i; simp only [price]; split_ifs
    · exact le_max_right _ _
    · exact ih i

private lemma price_congr_lt {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    {H H' : Fin T → Θ} (s : ℕ) (h : ∀ j : Fin T, (j : ℕ) < s → H j = H' j) :
    price M sel γ H s = price M sel γ H' s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hprev := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    simp only [price]; split_ifs with hs
    · rw [hprev, h ⟨s, hs⟩ (Nat.lt_succ_self s)]
    · exact hprev

private lemma price_update_self {k m T : ℕ} {Θ : Type*}
    (M : Model k m Θ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (γ : Fin T → Fin m → ℝ)
    (H : Fin T → Θ) (t : Fin T) (θ : Θ) :
    price M sel γ (Function.update H t θ) t = price M sel γ H t :=
  price_congr_lt M sel γ t fun _ hj => Function.update_of_ne (Fin.ne_of_lt hj) θ H

private lemma map_update_pi {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T) :
    ((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) =
      Measure.pi P := by
  have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas_upd (MeasurableSet.univ_pi hs)]
  let s' : Fin T → Set Θ := Function.update s t Set.univ
  have hpre : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi s') ×ˢ (s t) := by
    ext ⟨H, θ⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]; constructor
    · intro h; refine ⟨fun j => ?_, by simpa using h t⟩
      by_cases hjt : j = t
      · subst hjt; simp [s']
      · simp only [s', Function.update_of_ne hjt]; simpa [Function.update_of_ne hjt] using h j
    · rintro ⟨h1, h2⟩ j; by_cases hjt : j = t
      · subst hjt; simpa using h2
      · rw [Function.update_of_ne hjt]; simpa [s', Function.update_of_ne hjt] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ (fun j => P j (s' j)) (Finset.mem_univ t),
      ← Finset.mul_prod_erase Finset.univ (fun j => P j (s j)) (Finset.mem_univ t)]
  have hst : P t (s' t) = 1 := by simp [s']
  rw [hst, one_mul, mul_comm]; congr 1
  refine Finset.prod_congr rfl fun j hj => by simp [s', Function.update_of_ne (Finset.mem_erase.mp hj).1]

private lemma integral_pi_eq_integral_update {T : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)] (t : Fin T)
    {F : (Fin T → Θ) → ℝ} (hF : Integrable F (Measure.pi P)) :
    ∫ H, F H ∂Measure.pi P = ∫ H, (∫ θ, F (Function.update H t θ) ∂P t) ∂Measure.pi P := by
  have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
    refine measurable_pi_lambda _ fun j => ?_
    by_cases hjt : j = t
    · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
      rw [this]; exact measurable_snd
    · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
        ext z; simp [Function.update_of_ne hjt]
      rw [this]; exact (measurable_pi_apply j).comp measurable_fst
  have hmap := map_update_pi P t
  have hF_aesm : AEStronglyMeasurable F
      (((Measure.pi P).prod (P t)).map (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2)) := by
    rw [hmap]; exact hF.aestronglyMeasurable
  have hF_comp : Integrable (fun z : (Fin T → Θ) × Θ => F (Function.update z.1 t z.2))
      ((Measure.pi P).prod (P t)) := by
    have hF' : Integrable F (((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by
      rw [hmap]; exact hF
    exact (integrable_map_measure hF_aesm hmeas_upd.aemeasurable).mp hF'
  calc ∫ H, F H ∂Measure.pi P
      = ∫ H, F H ∂(((Measure.pi P).prod (P t)).map (fun z => Function.update z.1 t z.2)) := by rw [hmap]
    _ = ∫ z, F (Function.update z.1 t z.2) ∂((Measure.pi P).prod (P t)) :=
        integral_map hmeas_upd.aemeasurable hF_aesm
    _ = ∫ H, (∫ θ, F (Function.update H t θ) ∂P t) ∂Measure.pi P := integral_prod _ hF_comp

private lemma measurable_f_pair {k m : ℕ} {Θ α : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MeasurableSpace α]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : α → Fin k → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ a, x a ∈ M.X)
    {θ : α → Θ} (hθ_meas : Measurable θ) :
    Measurable (fun a => M.f (x a) (θ a)) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have hx' : Measurable (fun a => (⟨x a, hx_mem a⟩ : M.X)) := hx_meas.subtype_mk
  exact (continuous_f_comp M hA hρ).measurable.comp (hx'.prodMk hθ_meas)

private lemma measurable_g_pair {k m : ℕ} {Θ α : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [MeasurableSpace α]
    (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    {x : α → Fin k → ℝ} (hx_meas : Measurable x) (hx_mem : ∀ a, x a ∈ M.X)
    {θ : α → Θ} (hθ_meas : Measurable θ) (i : Fin m) :
    Measurable (fun a => M.g (x a) (θ a) i) := by
  have : SecondCountableTopology Θ := secondCountable_of_distEqRho M hA hρ
  have hx' : Measurable (fun a => (⟨x a, hx_mem a⟩ : M.X)) := hx_meas.subtype_mk
  exact (continuous_g_comp M hA hρ i).measurable.comp (hx'.prodMk hθ_meas)

private lemma measurable_price {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (γ : Fin T → Fin m → ℝ) (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (t : ℕ) : Measurable (fun H : Fin T → Θ => price M sel γ H t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    simp only [price]; split_ifs with ht
    · refine measurable_pi_lambda _ fun i => ?_
      have hsel_t : Measurable (fun H : Fin T → Θ => sel (price M sel γ H t) (H ⟨t, ht⟩)) :=
        hsel.measurable.comp (ih.prodMk (measurable_pi_apply (⟨t, ht⟩ : Fin T)))
      have hmem_t : ∀ H : Fin T → Θ, sel (price M sel γ H t) (H ⟨t, ht⟩) ∈ M.X := fun H =>
        hsel.mem _ (price_nonneg M sel γ H t) _
      have hg_t := measurable_g_pair M hA hρ hsel_t hmem_t (measurable_pi_apply (⟨t, ht⟩ : Fin T)) i
      exact (((measurable_pi_apply i).comp ih).add
        (measurable_const.mul (hg_t.sub measurable_const))).max measurable_const
    · exact ih

private lemma LQ_sub_le_of_wasserstein {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (Q₁ Q₂ : Measure Θ) [IsProbabilityMeasure Q₁] [IsProbabilityMeasure Q₂]
    (pbar : ℝ) (hpbar : 0 < pbar) (p : Fin m → ℝ) (hp : p ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => pbar))
    (hfin : wasserstein Q₁ Q₂ ≠ ⊤) :
    |LQ M Q₁ p - LQ M Q₂ p| ≤ max 1 pbar * ((m : ℝ) + 1) * (wasserstein Q₁ Q₂).toReal := by
  have h3 := lemma_3 M hA hρ Q₁ Q₂ pbar hpbar p hp
  have hL_nn : 0 ≤ max 1 pbar * ((m : ℝ) + 1) := by positivity
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hL_nn] at h3
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL_nn ENNReal.toReal_nonneg)).mp h3

private lemma LQ_eq_of_tieBreak {k m : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] (M : Model k m Θ) (hA : Assumption1ab M) (hρ : DistEqRho M)
    (Q : Measure Θ) [IsProbabilityMeasure Q]
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (p : Fin m → ℝ) (hp : 0 ≤ p) :
    LQ M Q p = ∫ θ, M.f (sel p θ) θ ∂Q - ∑ i, p i * ∫ θ, M.g (sel p θ) θ i ∂Q := by
  have hsel_m : Measurable (fun θ => sel p θ) := hsel.measurable.comp (measurable_const.prodMk measurable_id)
  have hsel_mem : ∀ θ, sel p θ ∈ M.X := fun θ => hsel.mem p hp θ
  have hint_f : Integrable (fun θ => M.f (sel p θ) θ) Q :=
    Integrable.of_bound (measurable_f_pair M hA hρ hsel_m hsel_mem measurable_id).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hA.abs_f_le _ (hsel_mem θ) θ)
  have hint_g : ∀ i : Fin m, Integrable (fun θ => M.g (sel p θ) θ i) Q := fun i =>
    Integrable.of_bound (measurable_g_pair M hA hρ hsel_m hsel_mem measurable_id i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hsel_mem θ) θ i)]
        exact hA.g_le_one _ (hsel_mem θ) θ i)
  have hh_eq : ∀ θ, h M p θ = M.lagrangian p (sel p θ) θ := fun θ => by
    unfold h
    refine le_antisymm ?_ (le_csSup ?_ ⟨sel p θ, hsel_mem θ, rfl⟩)
    · refine csSup_le ⟨_, ⟨sel p θ, hsel_mem θ, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩; exact hsel.isMaxOn p hp θ hx
    · refine ⟨M.lagrangian p (sel p θ) θ, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; exact hsel.isMaxOn p hp θ hx
  unfold LQ
  simp_rw [hh_eq, Model.lagrangian]
  rw [integral_sub hint_f (integrable_finsetSum _ fun i _ => (hint_g i).const_mul (p i)),
      integral_finsetSum _ fun i _ => (hint_g i).const_mul (p i)]
  simp_rw [integral_const_mul]

end OnlineWassPortDisp32

open OnlineWass

theorem solution {k m T : ℕ} {Θ : Type*} [MetricSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    (M : Model k m Θ) (q : ℝ) (hA : Assumption1 M q) (hρ : DistEqRho M)
    (hf0 : ∀ θ, 0 ≤ M.f 0 θ) (hT : 0 < T) (c : Fin m → ℝ) (hc : 0 ≤ c)
    (Phat : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (Phat t)]
    (phat : Fin m → ℝ) (xhat : Θ → Fin k → ℝ) (hplan : IsFluidPlan M c Phat phat xhat)
    (sel : (Fin m → ℝ) → Θ → Fin k → ℝ) (hsel : IsTieBreak M sel)
    (P : Fin T → Measure Θ) [∀ t, IsProbabilityMeasure (P t)]
    (WT : ℝ) (hWT : 0 ≤ WT) (hW : deviationBudget P Phat ≤ ENNReal.ofReal WT) :
    dual M c P (fun i => min (phat i) q) -
        ∫ H, virtualReward M sel (gammaHat M Phat xhat) H ∂Measure.pi P ≤
      (m : ℝ) * √(T : ℝ) / 2 + 2 * (q + 1) * ((m : ℝ) + 1) * WT := by
  let p' : Fin m → ℝ := fun i => min (phat i) q
  let γ : Fin T → Fin m → ℝ := gammaHat M Phat xhat
  have hplan' : IsFluidPlan M c Phat p' xhat :=
    (plan_price_bound M q hA hf0 c hc Phat phat xhat hplan).1
  have hp'_Icc : p' ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => q + 1) :=
    ⟨hplan'.phat_nonneg, fun i => (min_le_right (phat i) q).trans (by linarith)⟩
  have hq1_pos : 0 < q + 1 := by linarith [hA.q_pos]
  have hmax_q1 : max 1 (q + 1) = q + 1 := max_eq_right (by linarith [hA.q_pos])
  have hγ0 : ∀ t i, 0 ≤ γ t i := fun t i =>
    integral_nonneg fun θ => hA.g_nonneg _ (hplan.xhat_mem θ) θ i
  have hγ1 : ∀ t i, γ t i ≤ 1 := fun t i => by
    unfold γ gammaHat
    have hsel_m := hplan.measurable_xhat
    have hsel_mem := hplan.xhat_mem
    have hint_g : Integrable (fun θ => M.g (xhat θ) θ i) (Phat t) :=
      Integrable.of_bound
        (OnlineWassPortDisp32.measurable_g_pair M hA.toAssumption1ab hρ hsel_m hsel_mem measurable_id i).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun θ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hsel_mem θ) θ i)]
          exact hA.g_le_one _ (hsel_mem θ) θ i)
    have hle := integral_mono hint_g (integrable_const (1 : ℝ)) fun θ => hA.g_le_one _ (hsel_mem θ) θ i
    simpa [integral_const] using hle
  -- Extract finiteness and real sum bound on `wasserstein (P t) (Phat t)`.
  have hW_fin : ∀ t : Fin T, wasserstein (P t) (Phat t) ≠ ⊤ := fun t htop => by
    have hle : wasserstein (P t) (Phat t) ≤ ENNReal.ofReal WT :=
      (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ t)).trans hW
    rw [htop] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hle)
  have hW_sum : ∑ t : Fin T, (wasserstein (P t) (Phat t)).toReal ≤ WT := by
    have h1 : ENNReal.ofReal (∑ t : Fin T, (wasserstein (P t) (Phat t)).toReal) = deviationBudget P Phat := by
      unfold deviationBudget
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
      exact Finset.sum_congr rfl fun t _ => ENNReal.ofReal_toReal (hW_fin t)
    exact (ENNReal.ofReal_le_ofReal_iff hWT).mp (h1 ▸ hW)
  -- Step 1: `dual M c P p' - dual M c Phat p' ≤ (q + 1) * (m + 1) * WT`.
  have hdual_diff : dual M c P p' - dual M c Phat p' ≤
      (q + 1) * ((m : ℝ) + 1) * ∑ t, (wasserstein (P t) (Phat t)).toReal := by
    unfold dual
    have hsub : (∑ i, p' i * c i + ∑ t, LQ M (P t) p') - (∑ i, p' i * c i + ∑ t, LQ M (Phat t) p') =
        ∑ t, (LQ M (P t) p' - LQ M (Phat t) p') := by
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h3 := OnlineWassPortDisp32.LQ_sub_le_of_wasserstein M hA.toAssumption1ab hρ (P t) (Phat t)
      (q + 1) hq1_pos p' hp'_Icc (hW_fin t)
    rw [hmax_q1] at h3
    exact (le_abs_self _).trans h3
  -- Step 2: Per-period, per-profile bound using Lemma 5 + Lemma 3 + tie-break identity.
  have h5 := lemma_5 M hA.toAssumption1ab hρ hT c Phat p' xhat
  have hdual_decomp : dual M c Phat p' = ∑ t, (∑ i, γ t i * p' i + LQ M (Phat t) p') := (h5.2 hplan').1
  have hper_t_pt : ∀ (t : Fin T) (H : Fin T → Θ),
      (∑ i, γ t i * p' i + LQ M (Phat t) p') - ∫ θ, M.f (sel (price M sel γ H t) θ) θ ∂P t ≤
        ∑ i, price M sel γ H t i * (γ t i - ∫ θ, M.g (sel (price M sel γ H t) θ) θ i ∂P t) +
          (q + 1) * ((m : ℝ) + 1) * (wasserstein (P t) (Phat t)).toReal := by
    intro t H
    set pt := price M sel γ H t
    have hpt_nn : 0 ≤ pt := OnlineWassPortDisp32.price_nonneg M sel γ H t
    have hpt_Icc : pt ∈ Set.Icc (0 : Fin m → ℝ) (fun _ => q + 1) := by
      refine ⟨hpt_nn, fun i => ?_⟩
      have hnorm := lemma_4 M q hA hf0 hT γ hγ0 sel hsel H t (Nat.le_of_lt t.2)
      have hle := (norm_le_pi_norm pt i).trans hnorm
      rwa [Real.norm_eq_abs, abs_of_nonneg (hpt_nn i)] at hle
    have hlem5 := h5.1 hplan'.phat_nonneg hplan'.measurable_xhat hplan'.xhat_mem hplan'.isMaxOn t pt hpt_nn
    have hlem3 : LQ M (Phat t) pt - LQ M (P t) pt ≤
        (q + 1) * ((m : ℝ) + 1) * (wasserstein (P t) (Phat t)).toReal := by
      have h3 := OnlineWassPortDisp32.LQ_sub_le_of_wasserstein M hA.toAssumption1ab hρ (P t) (Phat t)
        (q + 1) hq1_pos pt hpt_Icc (hW_fin t)
      rw [hmax_q1, abs_sub_comm] at h3
      exact (le_abs_self _).trans h3
    have hLQ_pt := OnlineWassPortDisp32.LQ_eq_of_tieBreak M hA.toAssumption1ab hρ (P t) sel hsel pt hpt_nn
    have halg : ∑ i, γ t i * pt i - ∑ i, pt i * ∫ θ, M.g (sel pt θ) θ i ∂P t =
        ∑ i, pt i * (γ t i - ∫ θ, M.g (sel pt θ) θ i ∂P t) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  -- Step 3: Integrate `hper_t_pt` over `Measure.pi P` and combine with `one_step_dual`.
  have hmeas_pt := OnlineWassPortDisp32.measurable_price M hA.toAssumption1ab hρ γ sel hsel
  have hint_virt_t : ∀ t : Fin T,
      Integrable (fun H : Fin T → Θ => M.f (virtualAction M sel γ H t) (H t)) (Measure.pi P) := fun t => by
    have hv_m : Measurable (fun H : Fin T → Θ => virtualAction M sel γ H t) :=
      hsel.measurable.comp ((hmeas_pt t).prodMk (measurable_pi_apply t))
    have hv_mem : ∀ H, virtualAction M sel γ H t ∈ M.X := fun H =>
      hsel.mem _ (OnlineWassPortDisp32.price_nonneg M sel γ H t) _
    exact Integrable.of_bound
      (OnlineWassPortDisp32.measurable_f_pair M hA.toAssumption1ab hρ hv_m hv_mem (measurable_pi_apply t)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun H => by rw [Real.norm_eq_abs]; exact hA.abs_f_le _ (hv_mem H) _)
  have hint_virt_inner : ∀ t : Fin T,
      Integrable (fun H : Fin T → Θ => ∫ θ, M.f (sel (price M sel γ H t) θ) θ ∂P t) (Measure.pi P) ∧
      ∫ H, (∫ θ, M.f (sel (price M sel γ H t) θ) θ ∂P t) ∂Measure.pi P =
        ∫ H, M.f (virtualAction M sel γ H t) (H t) ∂Measure.pi P := by
    intro t
    have hupd := OnlineWassPortDisp32.integral_pi_eq_integral_update P t (hint_virt_t t)
    have heq_fn : (fun H : Fin T → Θ => ∫ θ, M.f (virtualAction M sel γ (Function.update H t θ) t)
        (Function.update H t θ t) ∂P t) =
        fun H => ∫ θ, M.f (sel (price M sel γ H t) θ) θ ∂P t := by
      ext H; simp only [virtualAction, OnlineWassPortDisp32.price_update_self, Function.update_self]
    have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
      refine measurable_pi_lambda _ fun j => ?_
      by_cases hjt : j = t
      · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
        rw [this]; exact measurable_snd
      · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
          ext z; simp [Function.update_of_ne hjt]
        rw [this]; exact (measurable_pi_apply j).comp measurable_fst
    have hmap := OnlineWassPortDisp32.map_update_pi P t
    have hcomp_int : Integrable (fun z : (Fin T → Θ) × Θ =>
        M.f (virtualAction M sel γ (Function.update z.1 t z.2) t) (Function.update z.1 t z.2 t))
        ((Measure.pi P).prod (P t)) := by
      have h := hint_virt_t t
      rw [← hmap] at h
      exact (integrable_map_measure h.aestronglyMeasurable hmeas_upd.aemeasurable).mp h
    have hint_left : Integrable (fun H => ∫ θ, M.f (sel (price M sel γ H t) θ) θ ∂P t) (Measure.pi P) := by
      rw [← heq_fn]; exact hcomp_int.integral_prod_left
    exact ⟨hint_left, by rw [← heq_fn, ← hupd]⟩
  have hint_cross_inner : ∀ t : Fin T,
      Integrable (fun H : Fin T → Θ =>
        ∑ i, price M sel γ H t i * (γ t i - ∫ θ, M.g (sel (price M sel γ H t) θ) θ i ∂P t)) (Measure.pi P) := by
    intro t
    refine integrable_finsetSum _ fun i _ => ?_
    have hv_m : Measurable (fun H : Fin T → Θ => virtualAction M sel γ H t) :=
      hsel.measurable.comp ((hmeas_pt t).prodMk (measurable_pi_apply t))
    have hv_mem : ∀ H, virtualAction M sel γ H t ∈ M.X := fun H =>
      hsel.mem _ (OnlineWassPortDisp32.price_nonneg M sel γ H t) _
    have hint_gH : Integrable (fun H : Fin T → Θ =>
        price M sel γ H t i * (γ t i - M.g (virtualAction M sel γ H t) (H t) i)) (Measure.pi P) := by
      refine Integrable.of_bound
        (((measurable_pi_apply i).comp (hmeas_pt t)).mul (measurable_const.sub
          (OnlineWassPortDisp32.measurable_g_pair M hA.toAssumption1ab hρ hv_m hv_mem (measurable_pi_apply t) i))).aestronglyMeasurable
        (q + 1) (Filter.Eventually.of_forall fun H => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (OnlineWassPortDisp32.price_nonneg M sel γ H t i)]
      have hnorm := lemma_4 M q hA hf0 hT γ hγ0 sel hsel H t (Nat.le_of_lt t.2)
      have hp : price M sel γ H t i ≤ q + 1 := by
        have hle := (norm_le_pi_norm (price M sel γ H t) i).trans hnorm
        rwa [Real.norm_eq_abs, abs_of_nonneg (OnlineWassPortDisp32.price_nonneg M sel γ H t i)] at hle
      have hdiff : |γ t i - M.g (virtualAction M sel γ H t) (H t) i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hγ0 t i, hγ1 t i, hA.g_nonneg _ (hv_mem H) (H t) i, hA.g_le_one _ (hv_mem H) (H t) i]
      nlinarith [OnlineWassPortDisp32.price_nonneg M sel γ H t i, abs_nonneg (γ t i - M.g (virtualAction M sel γ H t) (H t) i)]
    have hmeas_upd : Measurable (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2) := by
      refine measurable_pi_lambda _ fun j => ?_
      by_cases hjt : j = t
      · subst hjt; have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 j z.2 j) = Prod.snd := by ext z; simp
        rw [this]; exact measurable_snd
      · have : (fun z : (Fin T → Θ) × Θ => Function.update z.1 t z.2 j) = fun z => z.1 j := by
          ext z; simp [Function.update_of_ne hjt]
        rw [this]; exact (measurable_pi_apply j).comp measurable_fst
    have hmap := OnlineWassPortDisp32.map_update_pi P t
    have hcomp_int : Integrable (fun z : (Fin T → Θ) × Θ =>
        price M sel γ (Function.update z.1 t z.2) t i *
          (γ t i - M.g (virtualAction M sel γ (Function.update z.1 t z.2) t) (Function.update z.1 t z.2 t) i))
        ((Measure.pi P).prod (P t)) := by
      rw [← hmap] at hint_gH
      exact (integrable_map_measure hint_gH.aestronglyMeasurable hmeas_upd.aemeasurable).mp hint_gH
    have heq_fn : (fun H : Fin T → Θ => ∫ θ,
        price M sel γ (Function.update H t θ) t i *
          (γ t i - M.g (virtualAction M sel γ (Function.update H t θ) t) (Function.update H t θ t) i) ∂P t) =
        fun H => price M sel γ H t i * (γ t i - ∫ θ, M.g (sel (price M sel γ H t) θ) θ i ∂P t) := by
      ext H
      simp only [virtualAction, OnlineWassPortDisp32.price_update_self, Function.update_self]
      have hsel_θ : Measurable (fun θ : Θ => sel (price M sel γ H t) θ) :=
        hsel.measurable.comp (measurable_const.prodMk measurable_id)
      have hmem_θ : ∀ θ : Θ, sel (price M sel γ H t) θ ∈ M.X := fun θ =>
        hsel.mem _ (OnlineWassPortDisp32.price_nonneg M sel γ H t) θ
      have hint_gθ : Integrable (fun θ => M.g (sel (price M sel γ H t) θ) θ i) (P t) :=
        Integrable.of_bound
          (OnlineWassPortDisp32.measurable_g_pair M hA.toAssumption1ab hρ hsel_θ hmem_θ measurable_id i).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun θ => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hA.g_nonneg _ (hmem_θ θ) θ i)]
            exact hA.g_le_one _ (hmem_θ θ) θ i)
      rw [integral_const_mul, integral_sub (integrable_const _) hint_gθ, integral_const, smul_eq_mul]
      have hPt_one : (P t).real Set.univ = 1 := by simp [Measure.real]
      rw [hPt_one, one_mul]
    rw [← heq_fn]
    exact hcomp_int.integral_prod_left
  have hper_t_exp : ∀ t : Fin T,
      (∑ i, γ t i * p' i + LQ M (Phat t) p') -
          ∫ H, M.f (virtualAction M sel γ H t) (H t) ∂Measure.pi P ≤
        (√(T : ℝ) / 2) *
            (∫ H, ∑ i, price M sel γ H t i ^ 2 ∂Measure.pi P -
              ∫ H, ∑ i, price M sel γ H (t + 1) i ^ 2 ∂Measure.pi P) +
          (m : ℝ) / (2 * √(T : ℝ)) +
          (q + 1) * ((m : ℝ) + 1) * (wasserstein (P t) (Phat t)).toReal := by
    intro t
    have hmono := integral_mono ((integrable_const _).sub (hint_virt_inner t).1)
      ((hint_cross_inner t).add (integrable_const _)) (hper_t_pt t)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hmono
    rw [integral_sub (integrable_const _) (hint_virt_inner t).1,
        integral_add (hint_cross_inner t) (integrable_const _),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul] at hmono
    have hP_one : (Measure.pi P).real Set.univ = 1 := by simp [Measure.real]
    rw [hP_one, one_mul, one_mul, (hint_virt_inner t).2] at hmono
    have hos := (one_step_dual M hA.toAssumption1ab hρ hT γ hγ0 hγ1 sel hsel P t).2
    linarith
  -- Step 4: Sum over `t : Fin T` and telescope `∑ t, (E[‖p_t‖²] - E[‖p_{t+1}‖²])`.
  have hsum_t := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun t _ => hper_t_exp t
  have hvirt_sum : ∫ H, virtualReward M sel γ H ∂Measure.pi P =
      ∑ t : Fin T, ∫ H, M.f (virtualAction M sel γ H t) (H t) ∂Measure.pi P := by
    unfold virtualReward
    exact integral_finsetSum _ fun t _ => hint_virt_t t
  have htel_aux : ∀ (F : ℕ → ℝ) (N : ℕ), ∑ s ∈ Finset.range N, (F s - F (s + 1)) = F 0 - F N := by
    intro F N; induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have htel : ∑ t : Fin T,
      (∫ H, ∑ i, price M sel γ H t i ^ 2 ∂Measure.pi P -
        ∫ H, ∑ i, price M sel γ H (t + 1) i ^ 2 ∂Measure.pi P) =
      (∫ H, ∑ i, price M sel γ H 0 i ^ 2 ∂Measure.pi P) -
        (∫ H, ∑ i, price M sel γ H T i ^ 2 ∂Measure.pi P) := by
    let F : ℕ → ℝ := fun s => ∫ H, ∑ i, price M sel γ H s i ^ 2 ∂Measure.pi P
    change ∑ t : Fin T, (F t - F (t + 1)) = F 0 - F T
    rw [Fin.sum_univ_eq_sum_range (fun s => F s - F (s + 1)) T]
    exact htel_aux F T
  have hF0 : ∫ H, ∑ i, price M sel γ H 0 i ^ 2 ∂Measure.pi P = 0 := by simp [price]
  have hFT_nn : 0 ≤ ∫ H, ∑ i, price M sel γ H T i ^ 2 ∂Measure.pi P :=
    integral_nonneg fun H => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsum_m : ∑ _t : Fin T, (m : ℝ) / (2 * √(T : ℝ)) = (m : ℝ) * √(T : ℝ) / 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsqrt_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hT)
    have hsq : √(T : ℝ) * √(T : ℝ) = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
    field_simp [hsqrt_pos.ne']
    nlinarith [hsq]
  rw [Finset.sum_add_distrib] at hdual_decomp
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_t
  rw [← hdual_decomp, ← hvirt_sum, htel, hF0, zero_sub, hsum_m] at hsum_t
  have htel_nonpos : (√(T : ℝ) / 2) * -(∫ H, ∑ i, price M sel γ H T i ^ 2 ∂Measure.pi P) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr hFT_nn)
  have hW_mul : (q + 1) * ((m : ℝ) + 1) * ∑ t, (wasserstein (P t) (Phat t)).toReal ≤
      (q + 1) * ((m : ℝ) + 1) * WT :=
    mul_le_mul_of_nonneg_left hW_sum (by positivity)
  linarith
