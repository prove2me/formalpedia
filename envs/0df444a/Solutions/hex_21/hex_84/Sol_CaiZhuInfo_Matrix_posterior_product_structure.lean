-- Prove2me | solution 1 for CaiZhuInfo.Matrix.posterior_product_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:38:55.793821+00:00
-- url     : https://prove2.me/submissions/3dc35ea0-421b-4781-829e-efa4724773fd

import Mathlib
import Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open MeasureTheory
open scoped Classical ENNReal

set_option linter.unusedSectionVars false

namespace CZ_COST
open CaiZhuInfo.Matrix

theorem xlogb_bound (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x * Real.logb 2 x| ≤ 2 := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  have hl := Real.abs_log_mul_self_lt x h h1
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  unfold Real.logb
  rw [show x * (Real.log x / Real.log 2) = (Real.log x * x) / Real.log 2 by ring, abs_div,
    abs_of_pos (by linarith : (0:ℝ) < Real.log 2), div_le_iff₀ (by linarith)]
  linarith

theorem entropy_bound {H : Type} [Fintype H] (v : H → ℝ) (h0 : ∀ h, 0 ≤ v h)
    (h1 : ∀ h, v h ≤ 1) : |FuchsVdGraaf.entropy v| ≤ 2 * Fintype.card H := by
  unfold FuchsVdGraaf.entropy
  rw [abs_neg]
  calc |∑ x, v x * Real.logb 2 (v x)| ≤ ∑ x, |v x * Real.logb 2 (v x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : H, (2 : ℝ) := Finset.sum_le_sum fun x _ => xlogb_bound _ (h0 x) (h1 x)
    _ = 2 * Fintype.card H := by simp; ring

theorem entropy_measurable {Ω H : Type} [MeasurableSpace Ω] [Fintype H] (v : Ω → H → ℝ)
    (hv : ∀ h, Measurable fun ω => v ω h) :
    Measurable fun ω => FuchsVdGraaf.entropy (v ω) := by
  unfold FuchsVdGraaf.entropy
  refine Measurable.neg ?_
  refine Finset.measurable_sum _ fun h _ => ?_
  exact (hv h).mul ((hv h).log.div_const _)

variable {W S E H B : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
  [MeasurableSpace S] [MeasurableSpace E] [Fintype H]
  [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]

theorem integral_split (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν]
    (ρ : Measure E) [IsProbabilityMeasure ρ] (F : W × (S × E) → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂(μ.toMeasure.prod (ν.prod ρ)) =
      ∫ r, (∑ w, (μ w).toReal * ∫ e, F (w, (r, e)) ∂ρ) ∂ν := by
  have hint : Integrable F (μ.toMeasure.prod (ν.prod ρ)) :=
    Integrable.of_bound hF.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω)
  have hint2 : ∀ w, Integrable (fun c : S × E => F (w, c)) (ν.prod ρ) := fun w =>
    Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun c => by simpa [Real.norm_eq_abs] using hC (w, c))
  rw [integral_prod F hint, PMF.integral_eq_sum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_eq_mul, integral_const_mul, integral_prod _ (hint2 w)]
  · intro w _
    exact ((hint2 w).integral_prod_left).const_mul _

noncomputable def Kf (ρ : Measure E) (A : W × (S × E) → H) (r : S) (w : W) (h : H) : ℝ :=
  (ρ {e | A (w, (r, e)) = h}).toReal

noncomputable def gθ (μ : PMF W) (ρ : Measure E) (A : W × (S × E) → H) (θ : W → B) (b : B)
    (r : S) (h : H) : ℝ :=
  (∑ w, if θ w = b then (μ w).toReal * Kf ρ A r w h else 0) /
    (∑ w, if θ w = b then (μ w).toReal else 0)

theorem Kf_nonneg (ρ : Measure E) (A : W × (S × E) → H) (r w h) : 0 ≤ Kf ρ A r w h :=
  ENNReal.toReal_nonneg

theorem Kf_le_one (ρ : Measure E) [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (r w h) :
    Kf ρ A r w h ≤ 1 := by
  unfold Kf
  have := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := ρ) (s := {e | A (w, (r, e)) = h}))
  simpa using this

theorem Kf_measurable (ρ : Measure E) [IsProbabilityMeasure ρ] (A : W × (S × E) → H)
    (hA : ∀ h, MeasurableSet {ω | A ω = h}) (w h) : Measurable fun r => Kf ρ A r w h := by
  unfold Kf
  have hs : MeasurableSet {p : S × E | A (w, p) = h} :=
    (hA h).preimage measurable_prodMk_left
  exact (measurable_measure_prodMk_left hs).ennreal_toReal

theorem gθ_nonneg (μ : PMF W) (ρ : Measure E) (A : W × (S × E) → H) (θ : W → B) (b r h) :
    0 ≤ gθ μ ρ A θ b r h := by
  unfold gθ
  apply div_nonneg
  · exact Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _)
      · exact le_rfl
  · exact Finset.sum_nonneg fun w _ => by split_ifs <;> simp

theorem gθ_le_one (μ : PMF W) (ρ : Measure E) [IsProbabilityMeasure ρ] (A : W × (S × E) → H)
    (θ : W → B) (b r h) : gθ μ ρ A θ b r h ≤ 1 := by
  unfold gθ
  apply div_le_one_of_le₀
  · refine Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Kf_le_one _ _ _ _ _)
    · exact le_rfl
  · exact Finset.sum_nonneg fun w _ => by split_ifs <;> simp

theorem gθ_measurable (μ : PMF W) (ρ : Measure E) [IsProbabilityMeasure ρ]
    (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h}) (θ : W → B) (h : H) :
    Measurable fun p : B × S => gθ μ ρ A θ p.1 p.2 h := by
  apply measurable_from_prod_countable_right
  intro b
  unfold gθ
  dsimp only
  have : Measurable fun r => (∑ w, if θ w = b then (μ w).toReal * Kf ρ A r w h else 0) := by
    refine Finset.measurable_sum _ fun w _ => ?_
    split_ifs
    · exact (Kf_measurable ρ A hA w h).const_mul _
    · exact measurable_const
  convert this.div_const (∑ w, if θ w = b then (μ w).toReal else 0) using 1

theorem sum_fiber (θ : W → B) (f : W → ℝ) (φ : B → ℝ) :
    ∑ w, f w * φ (θ w) = ∑ b, φ b * ∑ w, (if θ w = b then f w else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [mul_comm]

theorem fiber_avg (θ : W → B) (m : W → ℝ) (hm : ∀ w, 0 ≤ m w) (c : B → ℝ) (K : W → ℝ) :
    ∑ w, m w * (c (θ w) * ((∑ v, if θ v = θ w then m v * K v else 0) /
      (∑ v, if θ v = θ w then m v else 0))) = ∑ w, m w * (c (θ w) * K w) := by
  have h1 := sum_fiber θ m (fun b => c b * ((∑ v, if θ v = b then m v * K v else 0) /
      (∑ v, if θ v = b then m v else 0)))
  have h2 := sum_fiber θ (fun w => m w * K w) c
  simp only at h1 h2
  rw [h1]
  have h2' : ∑ w, m w * (c (θ w) * K w) = ∑ w, m w * K w * c (θ w) :=
    Finset.sum_congr rfl fun w _ => by ring
  rw [h2', h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hD : (∑ v, if θ v = b then m v else 0) = 0
  · have hz : ∀ v, (if θ v = b then m v else 0) = 0 := by
      intro v
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => by
        split_ifs <;> simp [hm v])).1 hD v (Finset.mem_univ v)
      exact this
    have hN : (∑ v, if θ v = b then m v * K v else 0) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      have := hz v
      split_ifs at this ⊢ with hv
      · rw [this, zero_mul]
      · rfl
    rw [hD, hN]; simp
  · field_simp


section CE
variable (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν] (ρ : Measure E)
  [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h})
  (θ : W → B)
include hA

theorem V_measurable : Measurable (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) :=
  ((measurable_of_countable θ).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

theorem ce (h : H) :
    (fun ω : W × (S × E) => gθ μ ρ A θ (θ ω.1) ω.2.1 h) =ᵐ[μ.toMeasure.prod (ν.prod ρ)]
      (μ.toMeasure.prod (ν.prod ρ))[Set.indicator {ω | A ω = h} (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance] := by
  have hV := V_measurable (S := S) (E := E) A hA θ
  have hm : MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance ≤
      (inferInstance : MeasurableSpace (W × (S × E))) := measurable_iff_comap_le.1 hV
  have hg := gθ_measurable μ ρ A hA θ h
  have hgV : Measurable fun ω : W × (S × E) => gθ μ ρ A θ (θ ω.1) ω.2.1 h := hg.comp hV
  have hgb : ∀ ω : W × (S × E), |gθ μ ρ A θ (θ ω.1) ω.2.1 h| ≤ 1 := fun ω => by
    rw [abs_le]; constructor
    · linarith [gθ_nonneg μ ρ A θ (θ ω.1) ω.2.1 h]
    · exact gθ_le_one μ ρ A θ _ _ _
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
  · exact (integrable_const (1 : ℝ)).indicator (hA h)
  · intro s _ _
    exact (Integrable.of_bound hgV.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hgb ω)).integrableOn
  · intro s hs _
    obtain ⟨T, hT, rfl⟩ := hs
    have hVT : MeasurableSet ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T) := hV hT
    rw [← integral_indicator hVT, ← integral_indicator hVT]
    rw [integral_split μ ν ρ _ ((hgV.indicator hVT)) 1 (fun ω => by
        unfold Set.indicator; split_ifs
        · exact hgb ω
        · simp)]
    rw [integral_split μ ν ρ _ (((measurable_const.indicator (hA h))).indicator hVT) 1
      (fun ω => by unfold Set.indicator; split_ifs <;> simp)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have e1 : ∀ w, ∫ e, ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T).indicator
        (fun ω => gθ μ ρ A θ (θ ω.1) ω.2.1 h) (w, (r, e)) ∂ρ =
        (if (θ w, r) ∈ T then 1 else 0) * gθ μ ρ A θ (θ w) r h := by
      intro w
      by_cases hw : (θ w, r) ∈ T
      · simp [Set.indicator, hw]
      · simp [Set.indicator, hw]
    have e2 : ∀ w, ∫ e, ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T).indicator
        (Set.indicator {ω | A ω = h} fun _ => (1 : ℝ)) (w, (r, e)) ∂ρ =
        (if (θ w, r) ∈ T then 1 else 0) * Kf ρ A r w h := by
      intro w
      have hme : MeasurableSet {e : E | A (w, (r, e)) = h} :=
        (hA h).preimage (measurable_prodMk_left.comp measurable_prodMk_left)
      by_cases hw : (θ w, r) ∈ T
      · have : (fun e => ((fun ω : W × (S × E) => (θ ω.1, ω.2.1)) ⁻¹' T).indicator
            (Set.indicator {ω | A ω = h} fun _ => (1 : ℝ)) (w, (r, e))) =
            {e : E | A (w, (r, e)) = h}.indicator 1 := by
          funext e; simp [Set.indicator, hw]
        rw [this, integral_indicator_one hme]
        simp [hw, Kf, measureReal_def]
      · simp [Set.indicator, hw]
    simp only [e1, e2]
    exact fiber_avg θ (fun w => (μ w).toReal) (fun w => ENNReal.toReal_nonneg)
      (fun b => if (b, r) ∈ T then 1 else 0) (fun w => Kf ρ A r w h)
  · exact (hg.comp (comap_measurable _)).aestronglyMeasurable

theorem entropyGiven_eq :
    entropyGiven (μ.toMeasure.prod (ν.prod ρ)) A
      (MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance) =
      ∫ r, (∑ w, (μ w).toReal *
        FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ w) r h)) ∂ν := by
  have hV := V_measurable (S := S) (E := E) A hA θ
  unfold entropyGiven conditionalMass
  have hae : ∀ᵐ ω ∂(μ.toMeasure.prod (ν.prod ρ)), ∀ h,
      (μ.toMeasure.prod (ν.prod ρ))[Set.indicator {ω | A ω = h} (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance] ω =
        gθ μ ρ A θ (θ ω.1) ω.2.1 h :=
    ae_all_iff.2 fun h => (ce μ ν ρ A hA θ h).mono fun ω hω => hω.symm
  have hcongr : (fun ω : W × (S × E) => FuchsVdGraaf.entropy (fun a =>
      (μ.toMeasure.prod (ν.prod ρ))[Set.indicator {ω | A ω = a} (fun _ => (1 : ℝ)) |
        MeasurableSpace.comap (fun ω : W × (S × E) => (θ ω.1, ω.2.1)) inferInstance] ω)) =ᵐ[μ.toMeasure.prod (ν.prod ρ)]
      fun ω => FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ ω.1) ω.2.1 h) :=
    hae.mono fun ω hω => by simp only [hω]
  rw [integral_congr_ae hcongr]
  have hm : Measurable fun ω : W × (S × E) =>
      FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ ω.1) ω.2.1 h) :=
    entropy_measurable _ fun h => (gθ_measurable μ ρ A hA θ h).comp hV
  rw [integral_split μ ν ρ _ hm (2 * Fintype.card H) (fun ω => entropy_bound _
    (fun h => gθ_nonneg μ ρ A θ _ _ _) (fun h => gθ_le_one μ ρ A θ _ _ _))]
  simp

end CE


theorem exec_meas {Ω : Type} [MeasurableSpace Ω] (tree : CommunicationTree)
    (a b : Ω → List Bool → Bool) (ha : ∀ l, Measurable fun ω => a ω l)
    (hb : ∀ l, Measurable fun ω => b ω l) :
    ∀ (hist : List Bool) (o : tree.Outcome),
      MeasurableSet {ω | tree.executeOutcome (a ω) (b ω) hist = o} := by
  induction tree with
  | leaf =>
    intro hist o
    convert MeasurableSet.univ
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact Subsingleton.elim (α := Unit) _ _
  | alice zero one ih0 ih1 =>
    intro hist o
    rcases o with o | o
    · have : {ω | (CommunicationTree.alice zero one).executeOutcome (a ω) (b ω) hist = Sum.inl o}
          = {ω | a ω hist = false} ∩
            {ω | zero.executeOutcome (a ω) (b ω) (hist ++ [false]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (a ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((ha hist) (measurableSet_singleton false)).inter (ih0 _ _)
    · have : {ω | (CommunicationTree.alice zero one).executeOutcome (a ω) (b ω) hist = Sum.inr o}
          = {ω | a ω hist = true} ∩
            {ω | one.executeOutcome (a ω) (b ω) (hist ++ [true]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (a ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((ha hist) (measurableSet_singleton true)).inter (ih1 _ _)
  | bob zero one ih0 ih1 =>
    intro hist o
    rcases o with o | o
    · have : {ω | (CommunicationTree.bob zero one).executeOutcome (a ω) (b ω) hist = Sum.inl o}
          = {ω | b ω hist = false} ∩
            {ω | zero.executeOutcome (a ω) (b ω) (hist ++ [false]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (b ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((hb hist) (measurableSet_singleton false)).inter (ih0 _ _)
    · have : {ω | (CommunicationTree.bob zero one).executeOutcome (a ω) (b ω) hist = Sum.inr o}
          = {ω | b ω hist = true} ∩
            {ω | one.executeOutcome (a ω) (b ω) (hist ++ [true]) = o} := by
        ext ω
        simp only [CommunicationTree.executeOutcome, Set.mem_ofPred_eq, Set.mem_inter_iff]
        rcases Bool.eq_false_or_eq_true (b ω hist) with h | h <;> simp [h] <;>
          first | exact Sum.inl_injective.eq_iff | exact Sum.inr_injective.eq_iff
      rw [this]; exact ((hb hist) (measurableSet_singleton true)).inter (ih1 _ _)

theorem comap_eq_of {Ω T1 T2 : Type} [MeasurableSpace T1] [MeasurableSpace T2]
    (f : Ω → T1) (g : Ω → T2) (e1 : T1 → T2) (e2 : T2 → T1) (h1 : Measurable e1)
    (h2 : Measurable e2) (hf : ∀ ω, g ω = e1 (f ω)) (hg : ∀ ω, f ω = e2 (g ω)) :
    MeasurableSpace.comap f inferInstance = MeasurableSpace.comap g inferInstance := by
  apply le_antisymm
  · have : Measurable[MeasurableSpace.comap g inferInstance] f := by
      rw [show f = e2 ∘ g from funext hg]; exact h2.comp (comap_measurable g)
    exact measurable_iff_comap_le.1 this
  · have : Measurable[MeasurableSpace.comap f inferInstance] g := by
      rw [show g = e1 ∘ f from funext hf]; exact h1.comp (comap_measurable f)
    exact measurable_iff_comap_le.1 this


section Proto
variable {X Y Z : Type} [Fintype X] [Fintype Y]
  [MeasurableSpace X] [MeasurableSingletonClass X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y]

theorem outcome_meas (P : Protocol X Y Z) (h : P.tree.Outcome) :
    MeasurableSet {ω : P.Sample | P.outcomeVar ω = h} := by
  refine exec_meas P.tree (fun ω : P.Sample => P.sendA ω.1.1 ω.2.1 ω.2.2.1)
    (fun ω : P.Sample => P.sendB ω.1.2 ω.2.1 ω.2.2.2) ?_ ?_ [] h
  · intro l
    have G : Measurable fun p : X × (P.shared.Carrier × P.privateA.Carrier) =>
        P.sendA p.1 p.2.1 p.2.2 l :=
      measurable_from_prod_countable_right fun x => P.sendA_measurable x l
    exact G.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  · intro l
    have G : Measurable fun p : Y × (P.shared.Carrier × P.privateB.Carrier) =>
        P.sendB p.1 p.2.1 p.2.2 l :=
      measurable_from_prod_countable_right fun y => P.sendB_measurable y l
    exact G.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))))

theorem J_int (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν] (ρ : Measure E)
    [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h})
    (θ : W → B) :
    Integrable (fun r => ∑ w, (μ w).toReal *
      FuchsVdGraaf.entropy (fun h => gθ μ ρ A θ (θ w) r h)) ν := by
  refine integrable_finsetSum _ fun w _ => ?_
  refine Integrable.const_mul ?_ _
  refine Integrable.of_bound ?_ (2 * Fintype.card H) (Filter.Eventually.of_forall fun r => ?_)
  · exact (entropy_measurable _ fun h => (gθ_measurable μ ρ A hA θ h).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    exact entropy_bound _ (fun h => gθ_nonneg μ ρ A θ _ _ _) (fun h => gθ_le_one μ ρ A θ _ _ _)

theorem J_snd (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (r : S) :
    ∑ w, (μ w).toReal * FuchsVdGraaf.entropy (fun h => gθ μ ρ A Prod.snd w.2 r h) =
    ∑ y, (∑ x, mass μ (x, y)) * FuchsVdGraaf.entropy (fun h =>
      (∑ x, mass μ (x, y) * Kf ρ A r (x, y) h) / ∑ x, mass μ (x, y)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  funext h
  unfold gθ mass
  simp [Fintype.sum_prod_type]

theorem J_fst (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (r : S) :
    ∑ w, (μ w).toReal * FuchsVdGraaf.entropy (fun h => gθ μ ρ A Prod.fst w.1 r h) =
    ∑ x, (∑ y, mass μ (x, y)) * FuchsVdGraaf.entropy (fun h =>
      (∑ y, mass μ (x, y) * Kf ρ A r (x, y) h) / ∑ y, mass μ (x, y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  funext h
  unfold gθ mass
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp),
    Finset.sum_eq_single x (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem J_id (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (r : S) :
    ∑ w, (μ w).toReal * FuchsVdGraaf.entropy (fun h => gθ μ ρ A id (id w) r h) =
    ∑ x, ∑ y, mass μ (x, y) * FuchsVdGraaf.entropy (Kf ρ A r (x, y)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  unfold mass
  by_cases h0 : (μ (x, y)).toReal = 0
  · rw [h0]; simp
  · congr 2
    funext h
    unfold gθ
    simp only [id]
    rw [Finset.sum_eq_single (x, y) (fun b _ hb => by simp [hb]) (by simp),
      Finset.sum_eq_single (x, y) (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    field_simp

end Proto

end CZ_COST

open CaiZhuInfo.Matrix CZ_COST in
theorem CZ_COST.cost_formula {X Y Z : Type} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) (μ : PMF (X × Y)) :
    Integrable (fun r => finiteCost μ (fun x y h => P.outcomeKernel r x y h)) P.shared.law ∧
    P.informationCost μ =
      ∫ r, finiteCost μ (fun x y h => P.outcomeKernel r x y h) ∂P.shared.law := by
  have hA := outcome_meas P
  let ρ := P.privateA.law.prod P.privateB.law
  let J1 := fun r => ∑ w, (μ w).toReal *
    FuchsVdGraaf.entropy (fun h => gθ μ ρ P.outcomeVar Prod.snd w.2 r h)
  let J3 := fun r => ∑ w, (μ w).toReal *
    FuchsVdGraaf.entropy (fun h => gθ μ ρ P.outcomeVar Prod.fst w.1 r h)
  let J2 := fun r => ∑ w, (μ w).toReal *
    FuchsVdGraaf.entropy (fun h => gθ μ ρ P.outcomeVar id (id w) r h)
  have i1 : Integrable J1 P.shared.law := J_int μ P.shared.law ρ P.outcomeVar hA Prod.snd
  have i2 : Integrable J2 P.shared.law := J_int μ P.shared.law ρ P.outcomeVar hA id
  have i3 : Integrable J3 P.shared.law := J_int μ P.shared.law ρ P.outcomeVar hA Prod.fst
  have hfc : ∀ r, finiteCost μ (fun x y h => P.outcomeKernel r x y h) =
      J1 r + J3 r - 2 * J2 r := by
    intro r
    simp only [J1, J2, J3]
    rw [J_snd, J_fst, J_id]
    rfl
  have e1 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => (ω.1.2, ω.2.1)) = ∫ r, J1 r ∂P.shared.law :=
    entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA Prod.snd
  have e3 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => (ω.1.1, ω.2.1)) = ∫ r, J3 r ∂P.shared.law :=
    entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA Prod.fst
  have e2 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => ((ω.1.2, ω.2.1), ω.1.1)) =
      ∫ r, J2 r ∂P.shared.law := by
    have hc : observedSigma (fun ω : P.Sample => ((ω.1.2, ω.2.1), ω.1.1)) =
        MeasurableSpace.comap (fun ω : P.Sample => (id ω.1, ω.2.1)) inferInstance :=
      comap_eq_of _ _ (fun p : (Y × P.shared.Carrier) × X => ((p.2, p.1.1), p.1.2))
        (fun p : (X × Y) × P.shared.Carrier => ((p.1.2, p.2), p.1.1))
        (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => rfl)
    rw [hc]
    exact entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA id
  have e4 : entropyGiven (P.executionLaw μ) P.outcomeVar
      (observedSigma fun ω : P.Sample => ((ω.1.1, ω.2.1), ω.1.2)) =
      ∫ r, J2 r ∂P.shared.law := by
    have hc : observedSigma (fun ω : P.Sample => ((ω.1.1, ω.2.1), ω.1.2)) =
        MeasurableSpace.comap (fun ω : P.Sample => (id ω.1, ω.2.1)) inferInstance :=
      comap_eq_of _ _ (fun p : (X × P.shared.Carrier) × Y => ((p.1.1, p.2), p.1.2))
        (fun p : (X × Y) × P.shared.Carrier => ((p.1.1, p.2), p.1.2))
        (by fun_prop) (by fun_prop) (fun _ => rfl) (fun _ => rfl)
    rw [hc]
    exact entropyGiven_eq μ P.shared.law ρ P.outcomeVar hA id
  have hcongr : (fun r => finiteCost μ (fun x y h => P.outcomeKernel r x y h)) =
      fun r => J1 r + J3 r - 2 * J2 r := funext hfc
  refine ⟨?_, ?_⟩
  · rw [hcongr]; exact (i1.add i3).sub (i2.const_mul 2)
  · unfold Protocol.informationCost conditionalInformation
    have hs := integral_sub (μ := P.shared.law) (f := fun r => J1 r + J3 r)
      (g := fun r => 2 * J2 r) (i1.add i3) (i2.const_mul 2)
    have ha := integral_add (μ := P.shared.law) (f := fun r => J1 r) (g := fun r => J3 r) i1 i3
    have hm := integral_const_mul (μ := P.shared.law) 2 (fun r => J2 r)
    rw [e1, e2, e3, e4, hcongr]
    try simp only at hs ha hm
    rw [hs, ha, hm]
    ring

namespace CZ_RERR
open CaiZhuInfo.Matrix
def consA : (tree : CommunicationTree) → (List Bool → Bool) → List Bool → tree.Outcome → Prop
  | .leaf, _, _, _ => True
  | .alice zero _, a, h, .inl o => a h = false ∧ consA zero a (h ++ [false]) o
  | .alice _ one, a, h, .inr o => a h = true ∧ consA one a (h ++ [true]) o
  | .bob zero _, a, h, .inl o => consA zero a (h ++ [false]) o
  | .bob _ one, a, h, .inr o => consA one a (h ++ [true]) o

def consB : (tree : CommunicationTree) → (List Bool → Bool) → List Bool → tree.Outcome → Prop
  | .leaf, _, _, _ => True
  | .alice zero _, b, h, .inl o => consB zero b (h ++ [false]) o
  | .alice _ one, b, h, .inr o => consB one b (h ++ [true]) o
  | .bob zero _, b, h, .inl o => b h = false ∧ consB zero b (h ++ [false]) o
  | .bob _ one, b, h, .inr o => b h = true ∧ consB one b (h ++ [true]) o

theorem exec_iff : ∀ (tree : CommunicationTree) (a b : List Bool → Bool) (hist : List Bool)
    (o : tree.Outcome), tree.executeOutcome a b hist = o ↔ consA tree a hist o ∧ consB tree b hist o
  | .leaf, a, b, hist, o => by simp [consA, consB]; rfl
  | .alice zero one, a, b, hist, .inl o => by
      have ih := exec_iff zero a b (hist ++ [false]) o
      cases ha : a hist <;> simp [CommunicationTree.executeOutcome, consA, consB, ha] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .alice zero one, a, b, hist, .inr o => by
      have ih := exec_iff one a b (hist ++ [true]) o
      cases ha : a hist <;> simp [CommunicationTree.executeOutcome, consA, consB, ha] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .bob zero one, a, b, hist, .inl o => by
      have ih := exec_iff zero a b (hist ++ [false]) o
      cases hb : b hist <;> simp [CommunicationTree.executeOutcome, consA, consB, hb] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih
  | .bob zero one, a, b, hist, .inr o => by
      have ih := exec_iff one a b (hist ++ [true]) o
      cases hb : b hist <;> simp [CommunicationTree.executeOutcome, consA, consB, hb] <;>
        first | exact Sum.inl_injective.eq_iff.trans ih | exact Sum.inr_injective.eq_iff.trans ih

theorem exec_msgs : ∀ (tree : CommunicationTree) (a b : List Bool → Bool) (hist : List Bool),
    tree.execute a b hist = hist ++ tree.outcomeMessages (tree.executeOutcome a b hist)
  | .leaf, a, b, hist => by simp [CommunicationTree.execute, CommunicationTree.outcomeMessages]
  | .alice zero one, a, b, hist => by
      cases ha : a hist <;>
        simp [CommunicationTree.execute, CommunicationTree.executeOutcome,
          CommunicationTree.outcomeMessages, ha, exec_msgs zero, exec_msgs one]
  | .bob zero one, a, b, hist => by
      cases hb : b hist <;>
        simp [CommunicationTree.execute, CommunicationTree.executeOutcome,
          CommunicationTree.outcomeMessages, hb, exec_msgs zero, exec_msgs one]
end CZ_RERR

namespace CZ_RECT
open CaiZhuInfo.Matrix
noncomputable def ph (t : ℝ) : ℝ := t * Real.logb 2 t

theorem ph_mul (x y : ℝ) : ph (x * y) = y * ph x + x * ph y := by
  by_cases hx : x = 0
  · simp [ph, hx]
  by_cases hy : y = 0
  · simp [ph, hy]
  unfold ph; rw [Real.logb_mul hx hy]; ring

theorem entropy_eq {A : Type} [Fintype A] (v : A → ℝ) :
    FuchsVdGraaf.entropy v = -∑ a, ph (v a) := rfl

theorem mass_indep {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (x : X) (y : Y) :
    mass (independentLaw (uniformLaw X) (uniformLaw Y)) (x, y) =
      (Fintype.card X : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹ := by
  unfold mass independentLaw uniformLaw
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · simp [PMF.uniformOfFintype_apply, ENNReal.toReal_mul]
    · intro b _ hb; simp [Prod.ext_iff, Ne.symm hb]
    · simp
  · intro b _ hb
    rw [PMF.map_apply, tsum_fintype]
    simp [Prod.ext_iff, Ne.symm hb]
  · simp


theorem sum_mul_neg_sum {ι κ : Type} [Fintype ι] [Fintype κ] (c : ι → ℝ) (f : κ → ι → ℝ) :
    ∑ i, c i * -∑ k, f k i = -∑ k, ∑ i, c i * f k i := by
  simp only [mul_neg, Finset.mul_sum, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]

section rect
variable {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H] [Nonempty X] [Nonempty Y]

noncomputable def uX (X : Type) [Fintype X] : ℝ := (Fintype.card X : ℝ)⁻¹

theorem uX_pos (X : Type) [Fintype X] [Nonempty X] : 0 < uX X := by
  unfold uX; exact inv_pos.2 (by exact_mod_cast Fintype.card_pos)

theorem sum_uX (X : Type) [Fintype X] [Nonempty X] : ∑ _x : X, uX X = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; unfold uX
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

theorem mass_indep' (x : X) (y : Y) :
    mass (independentLaw (uniformLaw X) (uniformLaw Y)) (x, y) = uX X * uX Y := mass_indep x y

theorem finiteCost_rect (a : H → X → ℝ) (B : H → Y → ℝ) :
    finiteCost (independentLaw (uniformLaw X) (uniformLaw Y)) (fun x y h => a h x * B h y) =
      ∑ h, ((∑ y, uX Y * B h y) * (∑ x, uX X * ph (a h x) - ph (∑ x, uX X * a h x)) +
        (∑ x, uX X * a h x) * (∑ y, uX Y * ph (B h y) - ph (∑ y, uX Y * B h y))) := by
  unfold finiteCost
  simp only [mass_indep', entropy_eq]
  have h1 : ∑ _x : X, uX X * uX Y = uX Y := by
    rw [← Finset.sum_mul, sum_uX, one_mul]
  have h2 : ∑ _y : Y, uX X * uX Y = uX X := by
    rw [← Finset.mul_sum, sum_uX, mul_one]
  have h3 : ∀ y h, (∑ x, uX X * uX Y * (a h x * B h y)) / uX Y = (∑ x, uX X * a h x) * B h y := by
    intro y h
    rw [div_eq_iff (ne_of_gt (uX_pos Y)), Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h4 : ∀ x h, (∑ y, uX X * uX Y * (a h x * B h y)) / uX X = a h x * ∑ y, uX Y * B h y := by
    intro x h
    rw [div_eq_iff (ne_of_gt (uX_pos X)), Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h1, h2]
  simp only [h3, h4]
  simp only [ph_mul]
  simp only [sum_mul_neg_sum]
  have h5 : ∀ x : X, ∑ y : Y, uX X * uX Y * -∑ h, (B h y * ph (a h x) + a h x * ph (B h y)) =
      -∑ h, ∑ y : Y, uX X * uX Y * (B h y * ph (a h x) + a h x * ph (B h y)) := fun x =>
    sum_mul_neg_sum _ _
  simp only [Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset H))]
  rw [show ∀ (P1 P2 P3 : H → ℝ), -∑ h, P1 h + -∑ h, P2 h - 2 * -∑ h, P3 h =
      ∑ h, (-P1 h - P2 h + 2 * P3 h) by
    intro P1 P2 P3
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hA : ∑ y, uX Y * (B h y * ph (∑ x, uX X * a h x) + (∑ x, uX X * a h x) * ph (B h y)) =
      (∑ y, uX Y * B h y) * ph (∑ x, uX X * a h x) + (∑ x, uX X * a h x) * ∑ y, uX Y * ph (B h y) := by
    generalize (∑ x, uX X * a h x) = c
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hB : ∑ x, uX X * ((∑ y, uX Y * B h y) * ph (a h x) + a h x * ph (∑ y, uX Y * B h y)) =
      (∑ y, uX Y * B h y) * ∑ x, uX X * ph (a h x) + (∑ x, uX X * a h x) * ph (∑ y, uX Y * B h y) := by
    generalize (∑ y, uX Y * B h y) = c
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hC : ∑ x, ∑ y, uX X * uX Y * (B h y * ph (a h x) + a h x * ph (B h y)) =
      (∑ y, uX Y * B h y) * ∑ x, uX X * ph (a h x) + (∑ x, uX X * a h x) * ∑ y, uX Y * ph (B h y) := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := (Finset.univ : Finset Y)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hA, hB, hC]
  ring
end rect

theorem ph_eq (t : ℝ) : ph t = t * Real.log t / Real.log 2 := by
  unfold ph Real.logb; ring

theorem ph_jensen {ι : Type} [Fintype ι] (w v : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hv : ∀ i, 0 ≤ v i) : ph (∑ i, w i * v i) ≤ ∑ i, w i * ph (v i) := by
  have := Real.convexOn_mul_log.map_sum_le (t := Finset.univ) (w := w) (p := v)
    (fun i _ => hw i) hw1 (fun i _ => Set.mem_Ici.2 (hv i))
  simp only [smul_eq_mul] at this
  simp only [ph_eq]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ∑ i, w i * (v i * Real.log (v i) / Real.log 2) =
      (∑ i, w i * (v i * Real.log (v i))) / Real.log 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact div_le_div_of_nonneg_right this h2.le

theorem GX_nonneg {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x) :
    0 ≤ ∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x) := by
  have := ph_jensen (fun _ => uX X) a (fun _ => (uX_pos X).le) (sum_uX X) ha
  linarith

noncomputable def pmfR {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) : PMF α :=
  PMF.ofFintype (fun i => ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), h1, ENNReal.ofReal_one])

theorem mass_pmfR {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (i : α) : mass (pmfR w hw h1) i = w i := by
  unfold mass pmfR; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw i)]

theorem mean_pmfR {α : Type} [Fintype α] (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (g : α → ℝ) : mean (pmfR w hw h1) g = ∑ i, w i * g i := by
  unfold mean; simp only [mass_pmfR]

theorem ud_rect {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hA : 0 < ∑ x, uX X * a x) (hw : ∀ x, 0 ≤ uX X * a x / ∑ x, uX X * a x)
    (h1 : ∑ x, uX X * a x / ∑ x, uX X * a x = 1) :
    (∑ x, uX X * a x) * uniformDivergence (pmfR (fun x => uX X * a x / ∑ x, uX X * a x) hw h1) =
      ∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x) := by
  have hu := uX_pos X
  set S := ∑ x, a x with hS
  have hAS : ∑ x, uX X * a x = uX X * S := by rw [hS, Finset.mul_sum]
  have hSpos : 0 < S := by
    rw [hAS] at hA; exact pos_of_mul_pos_right hA hu.le
  unfold uniformDivergence finiteEntropy logTwo
  rw [entropy_eq]
  simp only [mass_pmfR]
  simp only [hAS]
  have e1 : ∀ x, ph (uX X * a x / (uX X * S)) = a x * ph (1 / S) + 1 / S * ph (a x) := by
    intro x; rw [← ph_mul]; congr 1; field_simp
  simp only [e1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← hS]
  have hN : Real.logb 2 (Fintype.card X) = - Real.logb 2 (uX X) := by
    unfold uX; rw [Real.logb_inv, neg_neg]
  rw [hN]
  unfold ph
  rw [Real.logb_mul hu.ne' hSpos.ne', one_div, Real.logb_inv]
  field_simp
  ring


end CZ_RECT

namespace CZ_PPS
open CaiZhuInfo.Matrix CZ_COST

theorem msgs_inj : ∀ (tree : CommunicationTree) (o o' : tree.Outcome),
    tree.outcomeMessages o = tree.outcomeMessages o' → o = o'
  | .leaf, o, o', _ => Subsingleton.elim (α := Unit) o o'
  | .alice zero one, .inl o, .inl o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj zero o o' h]
  | .alice zero one, .inl o, .inr o', h => by simp [CommunicationTree.outcomeMessages] at h
  | .alice zero one, .inr o, .inl o', h => by simp [CommunicationTree.outcomeMessages] at h
  | .alice zero one, .inr o, .inr o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj one o o' h]
  | .bob zero one, .inl o, .inl o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj zero o o' h]
  | .bob zero one, .inl o, .inr o', h => by simp [CommunicationTree.outcomeMessages] at h
  | .bob zero one, .inr o, .inl o', h => by simp [CommunicationTree.outcomeMessages] at h
  | .bob zero one, .inr o, .inr o', h => by
      simp only [CommunicationTree.outcomeMessages, List.cons.injEq, true_and] at h
      rw [msgs_inj one o o' h]

instance msc_list : MeasurableSingletonClass (List Bool) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

section gen
variable {W S E H : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
  [MeasurableSpace S] [MeasurableSpace E] [Fintype H]

noncomputable def Ψ (μ : PMF W) (ρ : Measure E) (A : W × (S × E) → H) (φ : W → ℝ) (h : H)
    (r : S) : ℝ :=
  (∑ w, (μ w).toReal * Kf ρ A r w h * φ w) / ∑ w, (μ w).toReal * Kf ρ A r w h

variable (μ : PMF W) (ν : Measure S) [IsProbabilityMeasure ν] (ρ : Measure E)
  [IsProbabilityMeasure ρ] (A : W × (S × E) → H) (hA : ∀ h, MeasurableSet {ω | A ω = h})
include hA

theorem inner_int (w : W) (r : S) (G : H → ℝ) :
    ∫ e, G (A (w, (r, e))) ∂ρ = ∑ h, G h * Kf ρ A r w h := by
  have hme : ∀ h, MeasurableSet {e : E | A (w, (r, e)) = h} := fun h =>
    (hA h).preimage (measurable_prodMk_left.comp measurable_prodMk_left)
  have : (fun e => G (A (w, (r, e)))) =
      fun e => ∑ h, ({e : E | A (w, (r, e)) = h}.indicator (fun _ => G h) e) := by
    funext e
    rw [Finset.sum_eq_single (A (w, (r, e)))]
    · simp [Set.indicator]
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this, integral_finsetSum]
  · refine Finset.sum_congr rfl fun h _ => ?_
    rw [integral_indicator_const _ (hme h)]
    simp [Kf, measureReal_def, mul_comm]
  · intro h _; exact (integrable_const _).indicator (hme h)

omit hA in
theorem D_nonneg (r : S) (h : H) : 0 ≤ ∑ w, (μ w).toReal * Kf ρ A r w h :=
  Finset.sum_nonneg fun w _ => mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _)

omit hA in
theorem ΨD (φ : W → ℝ) (r : S) (h : H) :
    Ψ μ ρ A φ h r * ∑ w, (μ w).toReal * Kf ρ A r w h =
      ∑ w, (μ w).toReal * Kf ρ A r w h * φ w := by
  unfold Ψ
  by_cases hD : (∑ w, (μ w).toReal * Kf ρ A r w h) = 0
  · have hz : ∀ w, (μ w).toReal * Kf ρ A r w h = 0 := fun w =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun w _ =>
        mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _))).1 hD w (Finset.mem_univ w)
    rw [hD]; simp [hz]
  · exact div_mul_cancel₀ _ hD

omit hA in
theorem sum_swap (φ : W → ℝ) (r : S) (q : H → Prop) :
    ∑ w, (μ w).toReal * ∑ h, (if q h then Ψ μ ρ A φ h r else 0) * Kf ρ A r w h =
      ∑ w, (μ w).toReal * ∑ h, (if q h then φ w else 0) * Kf ρ A r w h := by
  have e1 : ∀ (F : H → W → ℝ), ∑ w, (μ w).toReal * ∑ h, F h w = ∑ h, ∑ w, (μ w).toReal * F h w := by
    intro F; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [e1 (fun h w => (if q h then Ψ μ ρ A φ h r else 0) * Kf ρ A r w h),
    e1 (fun h w => (if q h then φ w else 0) * Kf ρ A r w h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hq : q h
  · simp only [hq, if_true]
    have := ΨD μ ρ A φ r h
    rw [Finset.mul_sum] at this
    calc ∑ w, (μ w).toReal * (Ψ μ ρ A φ h r * Kf ρ A r w h)
        = ∑ w, Ψ μ ρ A φ h r * ((μ w).toReal * Kf ρ A r w h) :=
          Finset.sum_congr rfl fun w _ => by ring
      _ = ∑ w, (μ w).toReal * Kf ρ A r w h * φ w := this
      _ = _ := Finset.sum_congr rfl fun w _ => by ring
  · simp [hq]

omit hA in
theorem Ψ_bound (φ : W → ℝ) (h0 : ∀ w, 0 ≤ φ w) (h1 : ∀ w, φ w ≤ 1) (h : H) (r : S) :
    0 ≤ Ψ μ ρ A φ h r ∧ Ψ μ ρ A φ h r ≤ 1 := by
  unfold Ψ
  have hD := D_nonneg μ ρ A r h
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun w _ => mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _)) (h0 w)) hD
  · apply div_le_one_of_le₀ _ hD
    exact Finset.sum_le_sum fun w _ => mul_le_of_le_one_right
      (mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _)) (h1 w)

theorem Ψ_meas (φ : W → ℝ) (h : H) :
    Measurable fun r => Ψ μ ρ A φ h r := by
  unfold Ψ
  refine Measurable.div ?_ ?_
  · exact Finset.measurable_sum _ fun w _ =>
      ((Kf_measurable ρ A hA w h).const_mul _).mul_const _
  · exact Finset.measurable_sum _ fun w _ => (Kf_measurable ρ A hA w h).const_mul _

theorem MA_meas (M : H → List Bool) : Measurable fun ω : W × (S × E) => M (A ω) := by
  apply measurable_to_countable'
  intro l
  have : (fun ω : W × (S × E) => M (A ω)) ⁻¹' {l} =
      ⋃ h ∈ Finset.univ.filter (fun h => M h = l), {ω | A ω = h} := by
    ext ω; simp
  rw [this]
  exact Finset.measurableSet_biUnion _ fun h _ => hA h

theorem T_meas (M : H → List Bool) :
    Measurable fun ω : W × (S × E) => (ω.2.1, M (A ω)) :=
  (measurable_fst.comp measurable_snd).prodMk (MA_meas A hA M)

theorem comp_T (M : H → List Bool) (hM : Function.Injective M) (Φ : H → S → ℝ)
    (hΦ : ∀ h, Measurable (Φ h)) :
    ∃ Φ' : S × List Bool → ℝ, Measurable Φ' ∧
      ∀ ω : W × (S × E), Φ (A ω) ω.2.1 = Φ' (ω.2.1, M (A ω)) := by
  refine ⟨fun p => ∑ h, if M h = p.2 then Φ h p.1 else 0, ?_, ?_⟩
  · apply measurable_from_prod_countable_left
    intro l
    show Measurable fun r => ∑ h, (if M h = l then Φ h r else 0)
    exact Finset.measurable_sum _ fun h _ => by
      by_cases hl : M h = l
      · simp only [hl, if_true]; exact hΦ h
      · simp only [hl, if_false]; exact measurable_const
  · intro ω
    simp only
    rw [Finset.sum_eq_single (A ω)]
    · simp
    · intro b _ hb; rw [if_neg]; intro hh; exact hb (hM hh)
    · simp

theorem ce2 (M : H → List Bool) (hM : Function.Injective M) (φ : W → ℝ) :
    (fun ω : W × (S × E) => Ψ μ ρ A φ (A ω) ω.2.1) =ᵐ[μ.toMeasure.prod (ν.prod ρ)]
      (μ.toMeasure.prod (ν.prod ρ))[fun ω => φ ω.1 |
        MeasurableSpace.comap (fun ω : W × (S × E) => (ω.2.1, M (A ω))) inferInstance] := by
  have hT := T_meas A hA M
  have hm : MeasurableSpace.comap (fun ω : W × (S × E) => (ω.2.1, M (A ω))) inferInstance ≤
      (inferInstance : MeasurableSpace (W × (S × E))) := measurable_iff_comap_le.1 hT
  set C : ℝ := ∑ w, |φ w|
  have hφC : ∀ w, |φ w| ≤ C := fun w =>
    Finset.single_le_sum (f := fun w => |φ w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  have hΨb : ∀ h r, |Ψ μ ρ A φ h r| ≤ C := by
    intro h r
    unfold Ψ
    have hD := D_nonneg μ ρ A r h
    rw [abs_div, abs_of_nonneg hD]
    have hN : |∑ w, (μ w).toReal * Kf ρ A r w h * φ w| ≤
        C * ∑ w, (μ w).toReal * Kf ρ A r w h := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (Kf_nonneg _ _ _ _ _))]
      nlinarith [hφC w, mul_nonneg (ENNReal.toReal_nonneg (a := μ w)) (Kf_nonneg ρ A r w h)]
    rcases hD.eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    · rw [div_le_iff₀ h0]; exact hN
  obtain ⟨Ψ', hΨ'm, hΨ'eq⟩ := comp_T A hA M hM (fun h r => Ψ μ ρ A φ h r)
    (fun h => Ψ_meas μ ρ A hA φ h)
  have hgV : Measurable fun ω : W × (S × E) => Ψ μ ρ A φ (A ω) ω.2.1 := by
    have : (fun ω : W × (S × E) => Ψ μ ρ A φ (A ω) ω.2.1) =
        fun ω => Ψ' (ω.2.1, M (A ω)) := funext hΨ'eq
    rw [this]; exact hΨ'm.comp hT
  have hφm : Measurable fun ω : W × (S × E) => φ ω.1 :=
    (measurable_of_countable φ).comp measurable_fst
  apply ae_eq_condExp_of_forall_setIntegral_eq hm
  · exact Integrable.of_bound hφm.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hφC ω.1)
  · intro s _ _
    exact (Integrable.of_bound hgV.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω => by
        simpa [Real.norm_eq_abs] using hΨb (A ω) ω.2.1)).integrableOn
  · intro s hs _
    obtain ⟨U, hU, rfl⟩ := hs
    have hTU : MeasurableSet ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' U) := hT hU
    rw [← integral_indicator hTU, ← integral_indicator hTU]
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [integral_split μ ν ρ _ (hgV.indicator hTU) C (fun ω => by
        unfold Set.indicator; split_ifs
        · exact hΨb _ _
        · simpa using hC0)]
    rw [integral_split μ ν ρ _ (hφm.indicator hTU) C (fun ω => by
        unfold Set.indicator; split_ifs
        · exact hφC _
        · simpa using hC0)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    have e1 : ∀ w, ∫ e, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' U).indicator
        (fun ω => Ψ μ ρ A φ (A ω) ω.2.1) (w, (r, e)) ∂ρ =
        ∑ h, (if (r, M h) ∈ U then Ψ μ ρ A φ h r else 0) * Kf ρ A r w h := by
      intro w
      rw [← inner_int ρ A hA w r (fun h => if (r, M h) ∈ U then Ψ μ ρ A φ h r else 0)]
      congr 1
    have e2 : ∀ w, ∫ e, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' U).indicator
        (fun ω => φ ω.1) (w, (r, e)) ∂ρ =
        ∑ h, (if (r, M h) ∈ U then φ w else 0) * Kf ρ A r w h := by
      intro w
      rw [← inner_int ρ A hA w r (fun h => if (r, M h) ∈ U then φ w else 0)]
      congr 1
    simp only [e1, e2]
    exact sum_swap μ ρ A φ r (fun h => (r, M h) ∈ U)
  · have : (fun ω : W × (S × E) => Ψ μ ρ A φ (A ω) ω.2.1) =
        fun ω => Ψ' (ω.2.1, M (A ω)) := funext hΨ'eq
    rw [this]
    exact (hΨ'm.comp (comap_measurable _)).aestronglyMeasurable


theorem atom_int (M : H → List Bool) (φ : W → ℝ) (r0 : S) (l0 : List Bool)
    (hπ : MeasurableSet ({(r0, l0)} : Set (S × List Bool))) :
    ∫ ω, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' {(r0, l0)}).indicator
        (fun ω => φ ω.1) ω ∂(μ.toMeasure.prod (ν.prod ρ)) =
      ν.real {r0} * ∑ w, (μ w).toReal * φ w *
        ∑ h, (if M h = l0 then Kf ρ A r0 w h else 0) := by
  have hT := T_meas A hA M
  have hTU := hT hπ
  set C : ℝ := ∑ w, |φ w|
  have hφC : ∀ w, |φ w| ≤ C := fun w =>
    Finset.single_le_sum (f := fun w => |φ w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hφm : Measurable fun ω : W × (S × E) => φ ω.1 :=
    (measurable_of_countable φ).comp measurable_fst
  rw [integral_split μ ν ρ _ (hφm.indicator hTU) C (fun ω => by
      unfold Set.indicator; split_ifs
      · exact hφC _
      · simpa using hC0)]
  have hr0 : MeasurableSet ({r0} : Set S) := by
    have : (fun r : S => (r, l0)) ⁻¹' {(r0, l0)} = {r0} := by ext r; simp
    rw [← this]; exact (measurable_id.prodMk measurable_const) hπ
  have e1 : ∀ r w, ∫ e, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' {(r0, l0)}).indicator
      (fun ω => φ ω.1) (w, (r, e)) ∂ρ =
      ∑ h, (if (r, M h) = (r0, l0) then φ w else 0) * Kf ρ A r w h := by
    intro r w
    rw [← inner_int ρ A hA w r (fun h => if (r, M h) = (r0, l0) then φ w else 0)]
    congr 1
    all_goals (funext e; simp [Set.indicator])
  simp only [e1]
  have e2 : (fun r => ∑ w, (μ w).toReal *
      ∑ h, (if (r, M h) = (r0, l0) then φ w else 0) * Kf ρ A r w h) =
      ({r0} : Set S).indicator (fun r => ∑ w, (μ w).toReal * φ w *
        ∑ h, (if M h = l0 then Kf ρ A r w h else 0)) := by
    funext r
    by_cases hr : r = r0
    · subst hr
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h _ => ?_
      by_cases hh : M h = l0 <;> simp [hh]
    · rw [Set.indicator_of_notMem (by simpa using hr)]
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [hr]
  rw [e2, integral_indicator hr0]
  rw [setIntegral_congr_fun hr0 (g := fun _ => ∑ w, (μ w).toReal * φ w *
      ∑ h, (if M h = l0 then Kf ρ A r0 w h else 0)) (fun r hr => by
        rw [Set.mem_singleton_iff.1 hr])]
  rw [setIntegral_const, smul_eq_mul]

theorem atom_ratio (M : H → List Bool) (hM : Function.Injective M) (φ : W → ℝ) (r0 : S)
    (h0 : H) (hπ : MeasurableSet ({(r0, M h0)} : Set (S × List Bool)))
    (hν : ν.real {r0} ≠ 0) :
    (∫ ω, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' {(r0, M h0)}).indicator
        (fun ω => φ ω.1) ω ∂(μ.toMeasure.prod (ν.prod ρ))) /
      (∫ ω, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' {(r0, M h0)}).indicator
        (fun ω => (fun _ => (1 : ℝ)) ω.1) ω ∂(μ.toMeasure.prod (ν.prod ρ))) =
      Ψ μ ρ A φ h0 r0 := by
  rw [atom_int μ ν ρ A hA M φ r0 _ hπ, atom_int μ ν ρ A hA M (fun _ => (1 : ℝ)) r0 _ hπ]
  have Q : ∀ w, ∑ h, (if M h = M h0 then Kf ρ A r0 w h else 0) = Kf ρ A r0 w h0 := by
    intro w
    rw [Finset.sum_eq_single h0]
    · simp
    · intro b _ hb; rw [if_neg]; intro hh; exact hb (hM hh)
    · simp
  simp only [Q, mul_one]
  rw [mul_div_mul_left _ _ hν]
  unfold Ψ
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring

theorem atom_zero (M : H → List Bool) (φ : W → ℝ) (r0 : S) (l0 : List Bool)
    (hπ : MeasurableSet ({(r0, l0)} : Set (S × List Bool))) (hno : ∀ h, M h ≠ l0) :
    ∫ ω, ((fun ω : W × (S × E) => (ω.2.1, M (A ω))) ⁻¹' {(r0, l0)}).indicator
        (fun ω => φ ω.1) ω ∂(μ.toMeasure.prod (ν.prod ρ)) = 0 := by
  rw [atom_int μ ν ρ A hA M φ r0 l0 hπ]
  simp [hno]

end gen

section fact
variable {X Y S E H : Type} [Fintype X] [Fintype Y] [Fintype H]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace S] [MeasurableSpace E]

theorem Ψ_fact (μ : PMF (X × Y)) (ρ : Measure E) (A : (X × Y) × (S × E) → H) (h : H) (r : S)
    (c : X → ℝ) (d : Y → ℝ)
    (hK : ∀ x y, (μ (x, y)).toReal * Kf ρ A r (x, y) h = c x * d y) (f : X → ℝ) (g : Y → ℝ) :
    Ψ μ ρ A (fun w => f w.1 * g w.2) h r =
      (∑ x, c x * f x) * (∑ y, d y * g y) / ((∑ x, c x) * ∑ y, d y) := by
  unfold Ψ
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.sum_mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  · rw [hK]; ring
  · rw [hK]

theorem alg2 (p q S T : ℝ) : p * q / (S * T) = p * T / (S * T) * (S * q / (S * T)) := by
  by_cases hS : S = 0
  · simp [hS]
  by_cases hT : T = 0
  · simp [hT]
  field_simp

end fact

open CZ_RECT

theorem ud_real {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hA : 0 < ∑ x, uX X * a x) :
    (∑ x, uX X * a x) * (logTwo (Fintype.card X) -
      FuchsVdGraaf.entropy (fun x => uX X * a x / ∑ x, uX X * a x)) =
      ∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x) := by
  have hw : ∀ x, 0 ≤ uX X * a x / ∑ x, uX X * a x := fun x =>
    div_nonneg (mul_nonneg (uX_pos X).le (ha x)) hA.le
  have h1 : ∑ x, uX X * a x / ∑ x, uX X * a x = 1 := by
    rw [← Finset.sum_div, div_self hA.ne']
  have := ud_rect a ha hA hw h1
  unfold uniformDivergence finiteEntropy at this
  rw [show mass (pmfR (fun x => uX X * a x / ∑ x, uX X * a x) hw h1) =
      fun x => uX X * a x / ∑ x, uX X * a x from funext (mass_pmfR _ hw h1)] at this
  exact this

theorem G_zero {X : Type} [Fintype X] [Nonempty X] (a : X → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hA : ∑ x, uX X * a x = 0) : ∑ x, uX X * ph (a x) - ph (∑ x, uX X * a x) = 0 := by
  have hz : ∀ x, uX X * a x = 0 := fun x =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (uX_pos X).le (ha x))).1 hA x
      (Finset.mem_univ x)
  have hz' : ∀ x, a x = 0 := fun x =>
    (mul_eq_zero.1 (hz x)).resolve_left (uX_pos X).ne'
  simp [hz', hA, ph]

section prot
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  (P : Protocol X Y Z)

noncomputable def aP (r : P.shared.Carrier) (h : P.tree.Outcome) (x : X) : ℝ :=
  (P.privateA.law {α | CZ_RERR.consA P.tree (P.sendA x r α) [] h}).toReal

noncomputable def bP (r : P.shared.Carrier) (h : P.tree.Outcome) (y : Y) : ℝ :=
  (P.privateB.law {β | CZ_RERR.consB P.tree (P.sendB y r β) [] h}).toReal

noncomputable def cP (r : P.shared.Carrier) (h : P.tree.Outcome) (x : X) : ℝ := uX X * aP P r h x

noncomputable def dP (r : P.shared.Carrier) (h : P.tree.Outcome) (y : Y) : ℝ := uX Y * bP P r h y

theorem rect (r : P.shared.Carrier) (x : X) (y : Y) (h : P.tree.Outcome) :
    Kf (P.privateA.law.prod P.privateB.law) P.outcomeVar r (x, y) h = aP P r h x * bP P r h y := by
  unfold Kf aP bP
  have : {e : P.privateA.Carrier × P.privateB.Carrier | P.outcomeVar ((x, y), (r, e)) = h} =
      {α | CZ_RERR.consA P.tree (P.sendA x r α) [] h} ×ˢ
        {β | CZ_RERR.consB P.tree (P.sendB y r β) [] h} := by
    ext e; simp only [Set.mem_ofPred_eq, Set.mem_prod]; exact CZ_RERR.exec_iff _ _ _ _ _
  rw [this, Measure.prod_prod, ENNReal.toReal_mul]

theorem trans_eq :
    P.transcriptVar = fun ω => (ω.2.1, P.tree.outcomeMessages (P.outcomeVar ω)) := by
  funext ω
  simp only [Protocol.transcriptVar, Protocol.transcript, Protocol.history, Protocol.outcomeVar]
  rw [CZ_RERR.exec_msgs, List.nil_append]

theorem hL (μ : PMF (X × Y)) : P.executionLaw μ =
    μ.toMeasure.prod (P.shared.law.prod (P.privateA.law.prod P.privateB.law)) := rfl

theorem cm_eq (μ : PMF (X × Y)) {B : Type} (V : X × Y → B) (b : B) (φ : X × Y → ℝ)
    (hφ : ∀ w, φ w = if V w = b then 1 else 0) :
    conditionalMass (P.executionLaw μ) (fun ω => V ω.1) (observedSigma P.transcriptVar) b
      =ᵐ[P.executionLaw μ]
      fun ω => Ψ μ (P.privateA.law.prod P.privateB.law) P.outcomeVar φ (P.outcomeVar ω) ω.2.1 := by
  unfold conditionalMass
  have e : Set.indicator {ω : P.Sample | V ω.1 = b} (fun _ => (1 : ℝ)) = fun ω => φ ω.1 := by
    funext ω; rw [hφ]; by_cases hv : V ω.1 = b <;> simp [Set.indicator, hv]
  rw [e, trans_eq P, hL P μ]
  exact (ce2 μ P.shared.law (P.privateA.law.prod P.privateB.law) P.outcomeVar (outcome_meas P)
    P.tree.outcomeMessages (msgs_inj P.tree) φ).symm

theorem hK_U (r : P.shared.Carrier) (h : P.tree.Outcome) (x : X) (y : Y) :
    ((independentLaw (uniformLaw X) (uniformLaw Y)) (x, y)).toReal *
      Kf (P.privateA.law.prod P.privateB.law) P.outcomeVar r (x, y) h = cP P r h x * dP P r h y := by
  rw [rect]
  have := mass_indep' (X := X) (Y := Y) x y
  unfold mass at this
  rw [this]; unfold cP dP; ring

theorem PF (r : P.shared.Carrier) (h : P.tree.Outcome) (f : X → ℝ) (g : Y → ℝ) :
    Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
      P.outcomeVar (fun w => f w.1 * g w.2) h r =
      (∑ x, cP P r h x * f x) * (∑ y, dP P r h y * g y) /
        ((∑ x, cP P r h x) * ∑ y, dP P r h y) :=
  Ψ_fact _ _ _ h r _ _ (hK_U P r h) f g

theorem PX_val (r : P.shared.Carrier) (h : P.tree.Outcome) (x : X) :
    Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
      P.outcomeVar (fun w => (if w.1 = x then (1 : ℝ) else 0) * 1) h r =
      cP P r h x * (∑ y, dP P r h y) / ((∑ x, cP P r h x) * ∑ y, dP P r h y) := by
  rw [PF P r h (fun x' => if x' = x then (1 : ℝ) else 0) (fun _ => 1)]
  simp only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem PY_val (r : P.shared.Carrier) (h : P.tree.Outcome) (y : Y) :
    Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
      P.outcomeVar (fun w => 1 * (if w.2 = y then (1 : ℝ) else 0)) h r =
      (∑ x, cP P r h x) * dP P r h y / ((∑ x, cP P r h x) * ∑ y, dP P r h y) := by
  rw [PF P r h (fun _ => 1) (fun y' => if y' = y then (1 : ℝ) else 0)]
  simp only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem PXY_val (r : P.shared.Carrier) (h : P.tree.Outcome) (x : X) (y : Y) :
    Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
      P.outcomeVar (fun w => (if w.1 = x then (1 : ℝ) else 0) * (if w.2 = y then (1 : ℝ) else 0))
        h r =
      cP P r h x * dP P r h y / ((∑ x, cP P r h x) * ∑ y, dP P r h y) := by
  rw [PF P r h (fun x' => if x' = x then (1 : ℝ) else 0) (fun y' => if y' = y then (1 : ℝ) else 0)]
  simp only [mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem PX_ae : ∀ᵐ ω ∂(P.executionLaw (independentLaw (uniformLaw X) (uniformLaw Y))), ∀ x,
    P.posteriorX (independentLaw (uniformLaw X) (uniformLaw Y)) x ω =
      Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
        P.outcomeVar (fun w => (if w.1 = x then (1 : ℝ) else 0) * 1) (P.outcomeVar ω) ω.2.1 := by
  rw [ae_all_iff]; intro x
  exact cm_eq P _ Prod.fst x _ (fun w => by simp)

theorem PY_ae : ∀ᵐ ω ∂(P.executionLaw (independentLaw (uniformLaw X) (uniformLaw Y))), ∀ y,
    P.posteriorY (independentLaw (uniformLaw X) (uniformLaw Y)) y ω =
      Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
        P.outcomeVar (fun w => 1 * (if w.2 = y then (1 : ℝ) else 0)) (P.outcomeVar ω) ω.2.1 := by
  rw [ae_all_iff]; intro y
  exact cm_eq P _ Prod.snd y _ (fun w => by simp)

theorem PXY_ae : ∀ᵐ ω ∂(P.executionLaw (independentLaw (uniformLaw X) (uniformLaw Y))), ∀ x y,
    P.posteriorXY (independentLaw (uniformLaw X) (uniformLaw Y)) x y ω =
      Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
        P.outcomeVar (fun w => (if w.1 = x then (1 : ℝ) else 0) * (if w.2 = y then (1 : ℝ) else 0))
        (P.outcomeVar ω) ω.2.1 := by
  rw [ae_all_iff]; intro x
  rw [ae_all_iff]; intro y
  refine cm_eq P _ id (x, y) _ (fun w => ?_)
  rcases w with ⟨a, b⟩
  by_cases ha : a = x <;> by_cases hb : b = y <;> simp [ha, hb]


theorem atomic_val (π : P.Transcript) (hπ : MeasurableSet {π})
    (hne : P.transcriptLaw (independentLaw (uniformLaw X) (uniformLaw Y)) {π} ≠ 0) :
    ∃ r0 h0, ∀ x y, P.atomicPosterior (independentLaw (uniformLaw X) (uniformLaw Y)) π x y =
      cP P r0 h0 x * dP P r0 h0 y / ((∑ x, cP P r0 h0 x) * ∑ y, dP P r0 h0 y) := by
  obtain ⟨r0, l0⟩ := π
  have hT := T_meas (W := X × Y) (S := P.shared.Carrier)
    (E := P.privateA.Carrier × P.privateB.Carrier) P.outcomeVar (outcome_meas P)
    P.tree.outcomeMessages
  have den : (P.transcriptLaw (independentLaw (uniformLaw X) (uniformLaw Y)) {(r0, l0)}).toReal =
      ∫ ω, ((fun ω : (X × Y) × (P.shared.Carrier × (P.privateA.Carrier × P.privateB.Carrier)) =>
        (ω.2.1, P.tree.outcomeMessages (P.outcomeVar ω))) ⁻¹' {(r0, l0)}).indicator
        (fun ω => (fun _ : X × Y => (1 : ℝ)) ω.1) ω
        ∂((independentLaw (uniformLaw X) (uniformLaw Y)).toMeasure.prod
          (P.shared.law.prod (P.privateA.law.prod P.privateB.law))) := by
    rw [Protocol.transcriptLaw, trans_eq P, Measure.map_apply hT hπ, ← measureReal_def,
      ← integral_indicator_one (hT hπ)]
    rfl
  have num : ∀ x y, ((P.executionLaw (independentLaw (uniformLaw X) (uniformLaw Y)))
      {ω | ω.1 = (x, y) ∧ P.transcriptVar ω = (r0, l0)}).toReal =
      ∫ ω, ((fun ω : (X × Y) × (P.shared.Carrier × (P.privateA.Carrier × P.privateB.Carrier)) =>
        (ω.2.1, P.tree.outcomeMessages (P.outcomeVar ω))) ⁻¹' {(r0, l0)}).indicator
        (fun ω => (fun w : X × Y => (if w.1 = x then (1 : ℝ) else 0) *
          (if w.2 = y then (1 : ℝ) else 0)) ω.1) ω
        ∂((independentLaw (uniformLaw X) (uniformLaw Y)).toMeasure.prod
          (P.shared.law.prod (P.privateA.law.prod P.privateB.law))) := by
    intro x y
    have hs : MeasurableSet {ω : P.Sample | ω.1 = (x, y) ∧ P.transcriptVar ω = (r0, l0)} := by
      rw [trans_eq P]
      exact (measurable_fst (measurableSet_singleton (x, y))).inter (hT hπ)
    rw [← measureReal_def, ← integral_indicator_one hs]
    congr 1
    funext ω
    rcases ω with ⟨⟨a, b⟩, c⟩
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      trans_eq P, Prod.mk.injEq, Pi.one_apply]
    by_cases ha : a = x <;> by_cases hb : b = y <;> simp [ha, hb]
  have hden_ne : (P.transcriptLaw (independentLaw (uniformLaw X) (uniformLaw Y))
      {(r0, l0)}).toReal ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hne, by unfold Protocol.transcriptLaw Protocol.executionLaw Protocol.coinsLaw; exact measure_ne_top _ _⟩
  by_cases hex : ∃ h0, P.tree.outcomeMessages h0 = l0
  swap
  · exfalso
    push_neg at hex
    apply hden_ne
    rw [den]
    exact atom_zero (independentLaw (uniformLaw X) (uniformLaw Y)) P.shared.law (P.privateA.law.prod P.privateB.law) P.outcomeVar (outcome_meas P) P.tree.outcomeMessages (fun _ => (1 : ℝ)) r0 l0 hπ hex
  obtain ⟨h0, rfl⟩ := hex
  have hν : P.shared.law.real {r0} ≠ 0 := by
    intro h
    apply hden_ne
    rw [den, atom_int (independentLaw (uniformLaw X) (uniformLaw Y)) P.shared.law (P.privateA.law.prod P.privateB.law) P.outcomeVar (outcome_meas P) P.tree.outcomeMessages (fun _ => (1 : ℝ)) r0 _ hπ, h, zero_mul]
  refine ⟨r0, h0, fun x y => ?_⟩
  unfold Protocol.atomicPosterior
  rw [num x y, den, atom_ratio (independentLaw (uniformLaw X) (uniformLaw Y)) P.shared.law (P.privateA.law.prod P.privateB.law) P.outcomeVar (outcome_meas P) P.tree.outcomeMessages (msgs_inj P.tree) (fun w : X × Y => (if w.1 = x then (1 : ℝ) else 0) * (if w.2 = y then (1 : ℝ) else 0)) r0 h0 hπ hν,
    PXY_val]

noncomputable def PhiP (h : P.tree.Outcome) (r : P.shared.Carrier) : ℝ :=
  (logTwo (Fintype.card X) - FuchsVdGraaf.entropy (fun x =>
    Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
      P.outcomeVar (fun w => (if w.1 = x then (1 : ℝ) else 0) * 1) h r)) +
  (logTwo (Fintype.card Y) - FuchsVdGraaf.entropy (fun y =>
    Ψ (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law)
      P.outcomeVar (fun w => 1 * (if w.2 = y then (1 : ℝ) else 0)) h r))

theorem PhiP_meas (h : P.tree.Outcome) : Measurable fun r => PhiP P h r := by
  unfold PhiP
  exact (measurable_const.sub (entropy_measurable _ fun x => Ψ_meas _ _ _ (outcome_meas P) _ h)).add
    (measurable_const.sub (entropy_measurable _ fun y => Ψ_meas _ _ _ (outcome_meas P) _ h))

theorem PhiP_bound (h : P.tree.Outcome) (r : P.shared.Carrier) :
    |PhiP P h r| ≤ |logTwo (Fintype.card X)| + 2 * Fintype.card X +
      (|logTwo (Fintype.card Y)| + 2 * Fintype.card Y) := by
  unfold PhiP
  have e1 := abs_le.1 (entropy_bound _ (fun x => (Ψ_bound (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law) P.outcomeVar (fun w : X × Y => (if w.1 = x then (1 : ℝ) else 0) * 1) (fun w => by by_cases hw : w.1 = x <;> simp [hw]) (fun w => by by_cases hw : w.1 = x <;> simp [hw]) h r).1) (fun x => (Ψ_bound (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law) P.outcomeVar (fun w : X × Y => (if w.1 = x then (1 : ℝ) else 0) * 1) (fun w => by by_cases hw : w.1 = x <;> simp [hw]) (fun w => by by_cases hw : w.1 = x <;> simp [hw]) h r).2))
  have e2 := abs_le.1 (entropy_bound _ (fun y => (Ψ_bound (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law) P.outcomeVar (fun w : X × Y => 1 * (if w.2 = y then (1 : ℝ) else 0)) (fun w => by by_cases hw : w.2 = y <;> simp [hw]) (fun w => by by_cases hw : w.2 = y <;> simp [hw]) h r).1) (fun y => (Ψ_bound (independentLaw (uniformLaw X) (uniformLaw Y)) (P.privateA.law.prod P.privateB.law) P.outcomeVar (fun w : X × Y => 1 * (if w.2 = y then (1 : ℝ) else 0)) (fun w => by by_cases hw : w.2 = y <;> simp [hw]) (fun w => by by_cases hw : w.2 = y <;> simp [hw]) h r).2))
  rw [abs_le]
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, le_abs_self (logTwo (Fintype.card X)),
    neg_abs_le (logTwo (Fintype.card X)), le_abs_self (logTwo (Fintype.card Y)),
    neg_abs_le (logTwo (Fintype.card Y))]

theorem cost_pt (r : P.shared.Carrier) :
    finiteCost (independentLaw (uniformLaw X) (uniformLaw Y)) (fun x y h => P.outcomeKernel r x y h) =
      ∑ w, ((independentLaw (uniformLaw X) (uniformLaw Y)) w).toReal *
        ∑ h, PhiP P h r * Kf (P.privateA.law.prod P.privateB.law) P.outcomeVar r w h := by
  have hk : (fun x y h => P.outcomeKernel r x y h) =
      fun x y h => (fun h x => aP P r h x) h x * (fun h y => bP P r h y) h y := by
    funext x y h; exact rect P r x y h
  rw [hk, finiteCost_rect]
  have e1 : ∑ w, ((independentLaw (uniformLaw X) (uniformLaw Y)) w).toReal *
        ∑ h, PhiP P h r * Kf (P.privateA.law.prod P.privateB.law) P.outcomeVar r w h =
      ∑ h, PhiP P h r * ((∑ x, cP P r h x) * ∑ y, dP P r h y) := by
    have DK : ∀ h, ∑ w, ((independentLaw (uniformLaw X) (uniformLaw Y)) w).toReal *
        Kf (P.privateA.law.prod P.privateB.law) P.outcomeVar r w h =
        (∑ x, cP P r h x) * ∑ y, dP P r h y := by
      intro h
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hK_U P r h x y
    simp only [← DK]
    calc _ = ∑ w, ∑ h, PhiP P h r * (((independentLaw (uniformLaw X) (uniformLaw Y)) w).toReal *
          Kf (P.privateA.law.prod P.privateB.law) P.outcomeVar r w h) :=
          Finset.sum_congr rfl fun w _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ => by ring
      _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm)
  rw [e1]
  refine Finset.sum_congr rfl fun h _ => ?_
  have ha : ∀ x, 0 ≤ aP P r h x := fun x => ENNReal.toReal_nonneg
  have hb : ∀ y, 0 ≤ bP P r h y := fun y => ENNReal.toReal_nonneg
  have hc : ∑ x, uX X * aP P r h x = ∑ x, cP P r h x := rfl
  have hd : ∑ y, uX Y * bP P r h y = ∑ y, dP P r h y := rfl
  have hc0 : 0 ≤ ∑ x, cP P r h x := Finset.sum_nonneg fun x _ => mul_nonneg (uX_pos X).le (ha x)
  have hd0 : 0 ≤ ∑ y, dP P r h y := Finset.sum_nonneg fun y _ => mul_nonneg (uX_pos Y).le (hb y)
  simp only [hc, hd]
  unfold PhiP
  simp only [PX_val, PY_val]
  rcases hc0.eq_or_lt with hA0 | hA
  · have g : ∑ x, uX X * ph (aP P r h x) - ph (∑ x, cP P r h x) = 0 := G_zero _ ha hA0.symm
    rw [g, ← hA0]; ring
  rcases hd0.eq_or_lt with hB0 | hB
  · have g : ∑ y, uX Y * ph (bP P r h y) - ph (∑ y, dP P r h y) = 0 := G_zero _ hb hB0.symm
    rw [g, ← hB0]; ring
  rw [show (fun x => cP P r h x * (∑ y, dP P r h y) / ((∑ x, cP P r h x) * ∑ y, dP P r h y)) =
      fun x => cP P r h x / ∑ x, cP P r h x from funext fun x => mul_div_mul_right _ _ hB.ne']
  rw [show (fun y => (∑ x, cP P r h x) * dP P r h y / ((∑ x, cP P r h x) * ∑ y, dP P r h y)) =
      fun y => dP P r h y / ∑ y, dP P r h y from funext fun y => mul_div_mul_left _ _ hA.ne']
  have u1 : (∑ x, cP P r h x) * (logTwo (Fintype.card X) -
      FuchsVdGraaf.entropy (fun x => cP P r h x / ∑ x, cP P r h x)) =
      ∑ x, uX X * ph (aP P r h x) - ph (∑ x, cP P r h x) := ud_real _ ha hA
  have u2 : (∑ y, dP P r h y) * (logTwo (Fintype.card Y) -
      FuchsVdGraaf.entropy (fun y => dP P r h y / ∑ y, dP P r h y)) =
      ∑ y, uX Y * ph (bP P r h y) - ph (∑ y, dP P r h y) := ud_real _ hb hB
  linear_combination -(∑ y, dP P r h y) * u1 - (∑ x, cP P r h x) * u2

end prot

end CZ_PPS

open CaiZhuInfo.Matrix CZ_COST CZ_PPS in
theorem solution {X Y Z : Type}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P : Protocol X Y Z) :
    let μ := independentLaw (uniformLaw X) (uniformLaw Y)
    (∀ᵐ ω ∂(P.executionLaw μ), ∀ x y,
      P.posteriorXY μ x y ω = P.posteriorX μ x ω * P.posteriorY μ y ω) ∧
    (∀ π : P.Transcript, MeasurableSet {π} → (P.transcriptLaw μ) {π} ≠ 0 →
      ∀ x y, P.atomicPosterior μ π x y =
        (∑ y', P.atomicPosterior μ π x y') * (∑ x', P.atomicPosterior μ π x' y)) ∧
    P.informationCost μ = ∫ ω,
      (logTwo (Fintype.card X) - FuchsVdGraaf.entropy (fun x => P.posteriorX μ x ω)) +
      (logTwo (Fintype.card Y) - FuchsVdGraaf.entropy (fun y => P.posteriorY μ y ω))
      ∂(P.executionLaw μ) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [PX_ae P, PY_ae P, PXY_ae P] with ω h1 h2 h3
    intro x y
    rw [h3, h1, h2, PXY_val, PX_val, PY_val]
    exact alg2 _ _ _ _
  · intro π hπ hne x y
    obtain ⟨r0, h0, hv⟩ := atomic_val P π hπ hne
    simp only [hv]
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
    exact alg2 _ _ _ _
  · rw [(cost_formula P (independentLaw (uniformLaw X) (uniformLaw Y))).2]
    have hae : (fun ω => (logTwo (Fintype.card X) - FuchsVdGraaf.entropy
          (fun x => P.posteriorX (independentLaw (uniformLaw X) (uniformLaw Y)) x ω)) +
        (logTwo (Fintype.card Y) - FuchsVdGraaf.entropy
          (fun y => P.posteriorY (independentLaw (uniformLaw X) (uniformLaw Y)) y ω)))
        =ᵐ[P.executionLaw (independentLaw (uniformLaw X) (uniformLaw Y))]
        fun ω => PhiP P (P.outcomeVar ω) ω.2.1 := by
      filter_upwards [PX_ae P, PY_ae P] with ω h1 h2
      unfold PhiP
      simp only [h1, h2]
    refine Eq.trans ?_ (integral_congr_ae hae).symm
    obtain ⟨Φ', hm, heq⟩ := comp_T (W := X × Y) P.outcomeVar (outcome_meas P)
      P.tree.outcomeMessages (msgs_inj P.tree) (fun h r => PhiP P h r) (fun h => PhiP_meas P h)
    have hmeas : Measurable fun ω :
        (X × Y) × (P.shared.Carrier × (P.privateA.Carrier × P.privateB.Carrier)) =>
        PhiP P (P.outcomeVar ω) ω.2.1 := by
      rw [show (fun ω : (X × Y) × (P.shared.Carrier × (P.privateA.Carrier × P.privateB.Carrier)) =>
          PhiP P (P.outcomeVar ω) ω.2.1) = fun ω => Φ' (ω.2.1, P.tree.outcomeMessages
            (P.outcomeVar ω)) from funext heq]
      exact hm.comp (T_meas _ (outcome_meas P) _)
    rw [hL P, integral_split _ P.shared.law (P.privateA.law.prod P.privateB.law) _ hmeas _
      (fun ω => PhiP_bound P _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [cost_pt P r]
    refine Finset.sum_congr rfl fun w _ => ?_
    congr 1
    exact (inner_int _ P.outcomeVar (outcome_meas P) w r (fun h => PhiP P h r)).symm
