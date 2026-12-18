-- Prove2me | solution 1 for CalibMechDesign.poolFiniteBeliefs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:34:43.623528+00:00
-- url     : https://prove2.me/submissions/005ea5e2-8acb-4e2a-9da7-53c2f3957842

import Definitions.hex_1e.hex_19.Def_CalibMechDesign_Static

open CalibMechDesign Finset MeasureTheory Set
open scoped ENNReal

theorem solution {Ω Θ A K : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype K]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Ω → Θ → ℝ) (a0 : A)
    (C : Belief Ω → (Θ → A → ℝ) → Prop) (hc : ∀ μ, Convex ℝ {r | C μ r})
    (w : K → ℝ) (hw : w ∈ stdSimplex ℝ K) (μ : K → Belief Ω) (r : K → Θ → A → ℝ)
    (hr : ∀ k t, r k t ∈ stdSimplex ℝ A) (hgood : ∀ k, 0 < w k → C (μ k) (r k))
    (hprior : ∀ ω, ∑ k, w k * (μ k).val ω = p ω) :
    TwoStageImplementableWith p f C (fun a t ω => f ω t * ∑ k, w k * ((μ k).val ω * r k t a)) := by
  classical
  let γ ω k := if p ω = 0 then w k else w k * (μ k).val ω / p ω
  have hγ (ω) : γ ω ∈ stdSimplex ℝ K := by
    by_cases h : p ω = 0
    · simpa [γ,h] using hw
    · refine ⟨fun k => by simpa [γ,h] using div_nonneg (mul_nonneg (hw.1 k) ((μ k).property.1 _)) (hp.1 _),?_⟩
      simp [γ,h,← sum_div,hprior]
  have hmass (ω k) : p ω * γ ω k = w k * (μ k).val ω := by
    by_cases h : p ω = 0
    · rw [h,zero_mul]
      apply le_antisymm (mul_nonneg (hw.1 _) ((μ k).property.1 _))
      exact (single_le_sum (fun j _ => mul_nonneg (hw.1 j) ((μ j).property.1 ω)) (mem_univ k)).trans (hprior ω ▸ h.le)
    · simp [γ,h]; field_simp
  let β (ω) : Measure (Belief Ω) := ∑ k, ENNReal.ofReal (γ ω k) • Measure.dirac (μ k)
  have hβ : IsExperiment β := fun ω => ⟨by simp [β,Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun k _ => (hγ ω).1 k),(hγ ω).2]⟩
  let τ : Measure (Belief Ω) := ∑ k, ENNReal.ofReal (w k) • Measure.dirac (μ k)
  have hτ : beliefDist p β = τ := by
    unfold beliefDist
    simp only [β,smul_sum,smul_smul,← ENNReal.ofReal_mul (hp.1 _),hmass]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    simp [← sum_smul,← ENNReal.ofReal_sum_of_nonneg (fun ω _ => mul_nonneg (hw.1 k) ((μ k).property.1 ω)),
      ← mul_sum,(μ k).property.2,τ]
  have hbp : BayesPlausible p β := by
    intro ω D hD
    rw [hτ,← lintegral_indicator hD]
    simp only [β,τ,Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,lintegral_finsetSum_measure,mul_sum]
    apply sum_congr rfl; intro k _
    by_cases h : μ k ∈ D
    · simp [h,hD,Measure.dirac_apply' _ hD,← ENNReal.ofReal_mul (hp.1 _),hmass,lintegral_smul_measure,
        restrict_dirac' hD, h, ENNReal.ofReal_mul (hw.1 k)]
      rfl
    · simp [h,Measure.dirac_apply' _ hD,lintegral_smul_measure]
  let I (b : Belief Ω) := univ.filter (fun k => μ k = b ∧ 0 < w k)
  let W b := ∑ k ∈ I b, w k
  let V : Finset (Belief Ω) := (univ.filter (fun k => 0 < w k)).image μ
  have hpos (b) (hb : b ∈ V) : 0 < W b := by
    obtain ⟨k,hk,he⟩ := mem_image.mp hb
    apply sum_pos' (fun k _ => hw.1 k)
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,he,(mem_filter.mp hk).2⟩,(mem_filter.mp hk).2⟩
  let R (b : Belief Ω) : Θ → A → ℝ := if b ∈ V then ∑ k ∈ I b, (w k / W b) • r k else fun _ a => if a = a0 then 1 else 0
  have hn (b) (hb : b ∈ V) : ∑ k ∈ I b, w k / W b = 1 := by rw [← sum_div,show (∑ k ∈ I b, w k) = W b from rfl,div_self (hpos b hb).ne']
  have hR (b) (hb : b ∈ V) : C b (R b) := by
    simp only [R,if_pos hb]
    apply (hc b).sum_mem (fun k _ => div_nonneg (hw.1 k) (hpos b hb).le) (hn b hb)
    intro k hk
    obtain ⟨he,hk'⟩ := (mem_filter.mp hk).2
    exact he ▸ hgood k hk'
  have hsimple (t b) : R b t ∈ stdSimplex ℝ A := by
    by_cases hb : b ∈ V
    · simp only [R,if_pos hb,Finset.sum_apply,Pi.smul_apply]
      exact (convex_stdSimplex ℝ A).sum_mem (fun k _ => div_nonneg (hw.1 _) (hpos b hb).le) (hn b hb) (fun k _ => hr k t)
    · simp only [R,if_neg hb]; exact ⟨fun a => by positivity, by simp⟩
  have hmeas (t a) : Measurable (fun b => R b t a) := by
    have e : (fun b => R b t a) = fun b => if b ∈ V then ∑ c ∈ V, (if b = c then R c t a else 0) else if a = a0 then 1 else 0 := by
      funext b; by_cases h : b ∈ V <;> simp [h,R]
    rw [e]
    exact Measurable.ite V.measurableSet (Finset.measurable_sum _ fun c _ => Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const measurable_const) measurable_const
  have hsupp : τ.support ⊆ (V : Set (Belief Ω)) := by
    apply Measure.support_subset_of_isClosed V.isClosed
    apply ae_finsetSum_measure_iff.mpr
    intro k _
    by_cases h : 0 < w k
    · apply Measure.ae_smul_measure
      change ∀ᵐ b ∂Measure.dirac (μ k), b ∈ V
      apply (ae_dirac_iff (p := fun b => b ∈ V) (show MeasurableSet {b | b ∈ V} from V.measurableSet)).mpr
      exact Finset.mem_image_of_mem μ (mem_filter.mpr ⟨mem_univ k,h⟩)
    · simp [ENNReal.ofReal_of_nonpos (le_of_not_gt h)]
  refine ⟨β,fun t b => R b t,hβ,hbp,⟨hsimple,hmeas⟩,fun b hb => hR b (hsupp (hτ ▸ hb)),?_⟩
  funext a t ω
  have hclass (b) (hb : b ∈ V) : (∑ k ∈ I b, w k * r k t a) = W b * R b t a := by
    simp only [R,if_pos hb,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl; intro k _; field_simp [(hpos b hb).ne']
  have hgroup (z : K → ℝ) : (∑ k, w k * ((μ k).val ω * z k)) =
      ∑ b ∈ V, b.val ω * ∑ k ∈ I b, w k * z k := by
    simp only [I,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl; intro k _
    by_cases h : 0 < w k
    · have hm : μ k ∈ V := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [h,hm]; ring
    · simp [h,le_antisymm (le_of_not_gt h) (hw.1 k)]
  have havg : ∑ k, w k * ((μ k).val ω * r k t a) = ∑ k, w k * ((μ k).val ω * R (μ k) t a) := by
    rw [hgroup,hgroup]
    apply sum_congr rfl; intro b hb
    rw [hclass b hb]
    congr 1
    calc
      W b * R b t a = ∑ k ∈ I b, w k * R b t a := by rw [sum_mul]
      _ = _ := sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2.1])
  unfold twoStageOutcome
  rw [havg,integral_finsetSum_measure (μ := fun k => ENNReal.ofReal (γ ω k) • Measure.dirac (μ k)) (fun k _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)]
  simp only [integral_smul_measure,integral_dirac,smul_eq_mul,ENNReal.toReal_ofReal ((hγ ω).1 _),mul_sum]
  apply sum_congr rfl; intro k _
  linear_combination -(f ω t * R (μ k) t a) * hmass ω k
