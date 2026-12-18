-- Prove2me | solution 1 for UnanimousConsent.corollary_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:14:36.15148+00:00
-- url     : https://prove2.me/submissions/1ebfb1df-1f33-4e44-9342-7fe635b3258e

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_f0.hex_02.Def_UnanimousConsent_Examples

open MeasureTheory Set ProbabilityTheory
namespace UnanimousConsent

lemma unif_apply (t : Set ℝ) : uniformPrior t = 2⁻¹ * volume (stateSpace ∩ t) := by
  unfold uniformPrior
  rw [cond_apply (show MeasurableSet stateSpace from measurableSet_Icc)]
  simp [stateSpace, Real.volume_Icc]
  norm_num

instance unif_prob : IsProbabilityMeasure uniformPrior := by
  unfold uniformPrior
  apply cond_isProbabilityMeasure_of_finite <;> simp [stateSpace, Real.volume_Icc]

lemma unif_real (t : Set ℝ) : uniformPrior.real t = volume.real (stateSpace ∩ t) / 2 := by
  rw [measureReal_def, unif_apply, ENNReal.toReal_mul, measureReal_def]
  simp; ring

lemma unif_real_Icc {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    uniformPrior.real (Icc a b) = (b - a) / 2 := by
  rw [unif_real, stateSpace, Icc_inter_Icc, max_eq_right ha, min_eq_right hb,
    Real.volume_real_Icc_of_le hab]

lemma unif_compl : uniformPrior stateSpaceᶜ = 0 := by
  rw [unif_apply]; simp

lemma unif_ac : uniformPrior ≪ volume := by
  unfold uniformPrior
  exact (Measure.smul_absolutelyContinuous).trans Measure.restrict_le_self.absolutelyContinuous

lemma pw_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {S A B : Set ℝ} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (c d e : ℝ) :
    ∫ θ in S, (c + d * A.indicator 1 θ + e * B.indicator 1 θ) ∂μ =
      c * μ.real S + d * μ.real (A ∩ S) + e * μ.real (B ∩ S) := by
  have iA : Integrable (fun θ => d * A.indicator (1 : ℝ → ℝ) θ) (μ.restrict S) :=
    ((integrable_const (1:ℝ)).indicator hA).const_mul d
  have iB : Integrable (fun θ => e * B.indicator (1 : ℝ → ℝ) θ) (μ.restrict S) :=
    ((integrable_const (1:ℝ)).indicator hB).const_mul e
  have i0 : Integrable (fun θ => c + d * A.indicator (1 : ℝ → ℝ) θ) (μ.restrict S) :=
    (integrable_const c).add iA
  rw [integral_add i0 iB, integral_add (integrable_const c) iA,
    integral_const_mul, integral_const_mul, integral_indicator_one hA, integral_indicator_one hB]
  simp [Measure.restrict_apply hA, Measure.restrict_apply hB, measureReal_def, mul_comm]


lemma fig1_u (ε θ : ℝ) : (fig1Env ε).u θ =
    -1 + (2 + 2 * ε) * (Ici 0).indicator 1 θ + 0 * (Ioi (1 / 2)).indicator 1 θ := by
  simp only [fig1Env, indicator, mem_Ici, Pi.one_apply]
  split_ifs <;> ring

lemma fig1t_u (ε θ : ℝ) : (fig1EnvTilde ε).u θ =
    -1 + (2 + 2 * ε) * (Ici 0).indicator 1 θ + (-4 * ε) * (Ioi (1 / 2)).indicator 1 θ := by
  simp only [fig1EnvTilde, fig1Env, indicator, mem_Ici, mem_Ioi, Pi.one_apply]
  split_ifs with h1 h2 h3 <;> first | (exfalso; linarith) | ring

lemma fig1_v (ε θ l : ℝ) : (fig1Env ε).v θ l =
    1 + (-2 - ε) * (Ici 0).indicator 1 θ + 0 * (Ioi (1 / 2)).indicator 1 θ := by
  simp only [fig1Env, indicator, mem_Ici, Pi.one_apply]
  split_ifs <;> ring

lemma fig1t_v (ε θ l : ℝ) : (fig1EnvTilde ε).v θ l = (fig1Env ε).v θ l := rfl

/-- notation: masses. -/
noncomputable def mx (S : Set ℝ) : ℝ := uniformPrior.real S
noncomputable def my (S : Set ℝ) : ℝ := uniformPrior.real (Ici 0 ∩ S)
noncomputable def mz (S : Set ℝ) : ℝ := uniformPrior.real (Ioi (1 / 2) ∩ S)

lemma fig1_intu (ε : ℝ) (S : Set ℝ) :
    ∫ θ in S, (fig1Env ε).u θ ∂uniformPrior = -mx S + (2 + 2 * ε) * my S := by
  simp_rw [fig1_u]
  rw [pw_integral measurableSet_Ici measurableSet_Ioi]
  simp [mx, my]

lemma fig1t_intu (ε : ℝ) (S : Set ℝ) :
    ∫ θ in S, (fig1EnvTilde ε).u θ ∂uniformPrior = -mx S + (2 + 2 * ε) * my S - 4 * ε * mz S := by
  simp_rw [fig1t_u]
  rw [pw_integral measurableSet_Ici measurableSet_Ioi]
  simp [mx, my, mz]; ring

lemma fig1_intv (ε l : ℝ) (S : Set ℝ) :
    ∫ θ in S, (fig1Env ε).v θ l ∂uniformPrior = mx S - (2 + ε) * my S := by
  simp_rw [fig1_v ε _ l]
  rw [pw_integral measurableSet_Ici measurableSet_Ioi]
  simp [mx, my]; ring

lemma dirac_acc (V : ℝ → ℝ) :
    (Measure.dirac (0:ℝ)).real {l | l ∈ ({0} : Set ℝ) ∧ 0 ≤ V l} = if 0 ≤ V 0 then 1 else 0 := by
  rw [measureReal_def, Measure.dirac_apply]
  by_cases h : 0 ≤ V 0 <;> simp [indicator, h]

lemma fig1_J (ε : ℝ) (S : Set ℝ) : (fig1Env ε).J S =
    (-mx S + (2 + 2 * ε) * my S) * (if 0 ≤ mx S - (2 + ε) * my S then 1 else 0) := by
  unfold Env.J
  change (∫ θ in S, (fig1Env ε).u θ ∂uniformPrior) * (Measure.dirac (0:ℝ)).real
    {l | l ∈ ({0} : Set ℝ) ∧ 0 ≤ ∫ θ in S, (fig1Env ε).v θ l ∂uniformPrior} = _
  rw [fig1_intu, dirac_acc (fun l => ∫ θ in S, (fig1Env ε).v θ l ∂uniformPrior)]
  rw [fig1_intv]

lemma fig1t_J (ε : ℝ) (S : Set ℝ) : (fig1EnvTilde ε).J S =
    (-mx S + (2 + 2 * ε) * my S - 4 * ε * mz S) *
      (if 0 ≤ mx S - (2 + ε) * my S then 1 else 0) := by
  unfold Env.J
  change (∫ θ in S, (fig1EnvTilde ε).u θ ∂uniformPrior) * (Measure.dirac (0:ℝ)).real
    {l | l ∈ ({0} : Set ℝ) ∧ 0 ≤ ∫ θ in S, (fig1Env ε).v θ l ∂uniformPrior} = _
  rw [fig1t_intu, dirac_acc (fun l => ∫ θ in S, (fig1Env ε).v θ l ∂uniformPrior)]
  rw [fig1_intv]

/-- `u` is `G`-integrable under the standing assumptions. -/
lemma integrable_u_aux (E : Env) (hE : E.Standing) : Integrable E.u E.G := by
  have := hE.G_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine Integrable.of_bound hE.u_meas.aestronglyMeasurable C ?_
  have : ∀ᵐ θ ∂E.G, θ ∈ stateSpace := by
    rw [ae_iff]; exact hE.G_supp
  filter_upwards [this] with θ hθ
  simpa [Real.norm_eq_abs] using hC θ hθ

/-- `J` is bounded above under the standing assumptions. -/
lemma J_le_bound_aux (E : Env) (hE : E.Standing) :
    ∃ C : ℝ, ∀ Θ₁, Θ₁ ⊆ stateSpace → E.J Θ₁ ≤ C := by
  have := hE.G_prob
  have := hE.F_prob
  obtain ⟨C, hC⟩ := hE.u_bdd
  refine ⟨C, fun Θ₁ hΘ₁ => ?_⟩
  have hn : ‖∫ θ in Θ₁, E.u θ ∂E.G‖ ≤ C * E.G.real Θ₁ :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun θ hθ => by simpa [Real.norm_eq_abs] using hC θ (hΘ₁ hθ))
  have hC0 : 0 ≤ C := by
    obtain ⟨θ, hθ, _⟩ := hE.u_neg
    exact (abs_nonneg _).trans (hC θ hθ)
  have hG1 : E.G.real Θ₁ ≤ 1 := measureReal_le_one
  have hF0 : 0 ≤ E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} := measureReal_nonneg
  have hF1 : E.F.real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ≤ 1 := measureReal_le_one
  unfold Env.J
  have h1 : (∫ θ in Θ₁, E.u θ ∂E.G) ≤ C := by
    have := (Real.norm_eq_abs _ ▸ hn)
    have := le_abs_self (∫ θ in Θ₁, E.u θ ∂E.G)
    nlinarith
  rcases le_total 0 (∫ θ in Θ₁, E.u θ ∂E.G) with h | h
  · nlinarith
  · nlinarith

lemma bddAbove_J_aux (E : Env) (hE : E.Standing) :
    BddAbove (E.J '' {Θ₁ | E.PStarFeasible Θ₁}) := by
  obtain ⟨C, hC⟩ := J_le_bound_aux E hE
  refine ⟨C, ?_⟩
  rintro _ ⟨Θ₁, hΘ₁, rfl⟩
  exact hC Θ₁ hΘ₁.2.1

lemma J_le_optValue_aux (E : Env) (hE : E.Standing) {Θ₁ : Set ℝ} (h : E.PStarFeasible Θ₁) :
    E.J Θ₁ ≤ E.optValue :=
  le_csSup (bddAbove_J_aux E hE) ⟨Θ₁, h, rfl⟩

lemma optValue_eq_of_solves_aux (E : Env) (hE : E.Standing) {Θ₁ : Set ℝ}
    (h : E.SolvesPStar Θ₁) : E.optValue = E.J Θ₁ := by
  apply le_antisymm
  · refine csSup_le (Set.Nonempty.image _ ⟨Θ₁, h.1⟩) ?_
    rintro _ ⟨Θ, hΘ, rfl⟩
    exact h.2 Θ hΘ
  · exact J_le_optValue_aux E hE h.1


lemma fig1_standing (ε : ℝ) (hε0 : 0 < ε) : (fig1Env ε).Standing where
  G_prob := unif_prob
  G_supp := unif_compl
  G_density := unif_ac
  Λ_meas := measurableSet_singleton 0
  F_prob := by unfold fig1Env; infer_instance
  F_supp := by simp [fig1Env]
  u_meas := by
    unfold fig1Env
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const
  u_bdd := ⟨1 + 2 * ε, fun θ _ => by
    simp only [fig1Env]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith⟩
  u_neg := ⟨-1, by simp [stateSpace], by norm_num [fig1Env]⟩
  u_pos := ⟨0, by simp [stateSpace], by simp [fig1Env]; linarith⟩
  v_meas := by
    unfold fig1Env
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      measurable_const measurable_const
  v_bdd := ⟨1 + ε, fun θ _ l _ => by
    simp only [fig1Env]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith⟩
  v_strictMono := fun θ _ => by
    intro a ha b hb hab
    simp only [fig1Env, mem_singleton_iff] at ha hb
    subst ha; subst hb; exact absurd hab (lt_irrefl _)
  v_neg := fun l _ => ⟨0, by simp [stateSpace], by simp [fig1Env]; linarith⟩
  v_pos := fun l _ => ⟨-1, by simp [stateSpace], by norm_num [fig1Env]⟩

lemma fig1t_standing (ε : ℝ) (hε0 : 0 < ε) : (fig1EnvTilde ε).Standing where
  G_prob := unif_prob
  G_supp := unif_compl
  G_density := unif_ac
  Λ_meas := measurableSet_singleton 0
  F_prob := by unfold fig1EnvTilde fig1Env; infer_instance
  F_supp := by simp [fig1EnvTilde, fig1Env]
  u_meas := by
    unfold fig1EnvTilde
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Ici measurable_const measurable_const)
  u_bdd := ⟨1 + 2 * ε, fun θ _ => by
    simp only [fig1EnvTilde]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith⟩
  u_neg := ⟨-1, by simp [stateSpace], by simp [fig1EnvTilde]; norm_num⟩
  u_pos := ⟨0, by simp [stateSpace], by norm_num [fig1EnvTilde]; linarith⟩
  v_meas := (fig1_standing ε hε0).v_meas
  v_bdd := (fig1_standing ε hε0).v_bdd
  v_strictMono := (fig1_standing ε hε0).v_strictMono
  v_neg := (fig1_standing ε hε0).v_neg
  v_pos := (fig1_standing ε hε0).v_pos


lemma mx_Θ : mx stateSpace = 1 := by
  rw [mx, unif_real, inter_self, stateSpace, Real.volume_real_Icc_of_le (by norm_num)]; norm_num

lemma my_Θ : my stateSpace = 1 / 2 := by
  rw [my, show Ici (0:ℝ) ∩ stateSpace = Icc 0 1 by
    ext x; simp [stateSpace]; intro h _; linarith]
  rw [unif_real_Icc (by norm_num) le_rfl (by norm_num)]; norm_num

lemma mz_Θ : mz stateSpace = 1 / 4 := by
  rw [mz, unif_real, show stateSpace ∩ (Ioi (1 / 2 : ℝ) ∩ stateSpace) = Ioc (1/2) 1 by
    ext x; simp [stateSpace]; constructor
    · intro h; exact ⟨h.2.1, h.1.2⟩
    · intro h; exact ⟨⟨by linarith [h.1], h.2⟩, h.1, by linarith [h.1], h.2⟩]
  rw [Real.volume_real_Ioc_of_le (by norm_num)]; norm_num

lemma mass_facts (S : Set ℝ) (hS : S ⊆ stateSpace) :
    0 ≤ my S ∧ my S ≤ mx S ∧ my S ≤ 1 / 2 ∧ 0 ≤ mz S ∧ my S ≤ mz S + 1 / 4 ∧ mx S ≤ 1 := by
  refine ⟨measureReal_nonneg, measureReal_mono inter_subset_right, ?_, measureReal_nonneg, ?_,
    measureReal_le_one⟩
  · calc my S ≤ uniformPrior.real (Icc 0 1) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x hx; exact ⟨hx.1, (hS hx.2).2⟩
      _ = 1 / 2 := by rw [unif_real_Icc (by norm_num) le_rfl (by norm_num)]; norm_num
  · calc my S ≤ uniformPrior.real ((Ioi (1/2) ∩ S) ∪ Icc 0 (1/2)) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x hx
          by_cases h : 1/2 < x
          · exact Or.inl ⟨h, hx.2⟩
          · exact Or.inr ⟨hx.1, le_of_not_gt h⟩
      _ ≤ mz S + uniformPrior.real (Icc 0 (1/2)) := measureReal_union_le _ _
      _ = mz S + 1 / 4 := by rw [unif_real_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num


lemma fig1_J_le (ε : ℝ) (hε0 : 0 < ε) (S : Set ℝ) (hS : (fig1Env ε).PStarFeasible S) :
    (fig1Env ε).J S ≤ 0 := by
  rw [fig1_J]
  obtain ⟨hm, hsub, hic⟩ := hS
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mass_facts S hsub
  split_ifs with hacc
  · rcases eq_empty_or_nonempty S with hS0 | hS0
    · subst hS0; simp [mx, my]
    · exfalso
      have hic' := hic hS0.ne_empty
      rw [setIntegral_sdiff hm (integrable_u_aux _ (fig1_standing ε hε0)).integrableOn hsub] at hic'
      change (∫ θ in stateSpace, (fig1Env ε).u θ ∂uniformPrior) -
        (∫ θ in S, (fig1Env ε).u θ ∂uniformPrior) ≤ 0 at hic'
      rw [fig1_intu, fig1_intu, mx_Θ, my_Θ] at hic'
      nlinarith
  · simp

lemma fig1t_J_le (ε : ℝ) (hε0 : 0 < ε) (S : Set ℝ) (hsub : S ⊆ stateSpace) :
    (fig1EnvTilde ε).J S ≤ ε / 4 := by
  rw [fig1t_J]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mass_facts S hsub
  split_ifs with hacc
  · nlinarith
  · simp; linarith

lemma S0_facts (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    mx (Icc (-(1 + ε) / 2) (1 / 2)) = (2 + ε) / 4 ∧ my (Icc (-(1 + ε) / 2) (1 / 2)) = 1 / 4 ∧
      mz (Icc (-(1 + ε) / 2) (1 / 2)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mx, unif_real_Icc (by linarith) (by norm_num) (by linarith)]; ring
  · rw [my, show Ici (0:ℝ) ∩ Icc (-(1 + ε) / 2) (1 / 2) = Icc 0 (1/2) by
      ext x; simp only [mem_inter_iff, mem_Ici, mem_Icc]; constructor
      · intro h; exact ⟨h.1, h.2.2⟩
      · intro h; exact ⟨h.1, by linarith [h.1], h.2⟩]
    rw [unif_real_Icc (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [mz, show Ioi (1 / 2 : ℝ) ∩ Icc (-(1 + ε) / 2) (1 / 2) = ∅ by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_empty_iff_false, iff_false]
      intro h; linarith [h.1, h.2.2]]
    simp


lemma fig1t_full_J (ε : ℝ) (hε0 : 0 < ε) : (fig1EnvTilde ε).J (fig1EnvTilde ε).fullLearningSet ≤ 0 := by
  set S := (fig1EnvTilde ε).fullLearningSet
  have hsub : S ⊆ stateSpace := fun x hx => hx.1
  have hpos : S ⊆ Ici 0 := by
    intro x hx
    by_contra h
    simp only [mem_Ici, not_le] at h
    have := hx.2
    simp only [fig1EnvTilde] at this
    rw [if_neg (by linarith), if_neg (by linarith)] at this
    linarith
  have hy : my S = mx S := by rw [my, inter_eq_right.mpr hpos]; rfl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mass_facts S hsub
  rw [fig1t_J]
  split_ifs with hacc
  · rw [hy] at hacc ⊢
    have hx0 : mx S ≤ 0 := by nlinarith
    nlinarith
  · simp

lemma fullLearning_feasible (E : Env) (hE : E.Standing) : E.PStarFeasible E.fullLearningSet := by
  refine ⟨measurableSet_Icc.inter (measurableSet_le measurable_const hE.u_meas),
    fun x hx => hx.1, fun _ => ?_⟩
  have hm : MeasurableSet (stateSpace \ E.fullLearningSet) :=
    measurableSet_Icc.diff (measurableSet_Icc.inter (measurableSet_le measurable_const hE.u_meas))
  apply setIntegral_nonpos hm
  intro x hx
  have : ¬ (0 ≤ E.u x) := fun h => hx.2 ⟨hx.1, h⟩
  linarith [not_le.mp this]

end UnanimousConsent

open UnanimousConsent

theorem solution :
    (∀ E : Env, E.Standing →
      E.PStarFeasible E.fullLearningSet ∧ E.J E.fullLearningSet ≤ E.optValue) ∧
    ∃ E : Env, E.Standing ∧ E.J E.fullLearningSet < E.optValue := by
  refine ⟨fun E hE => ⟨fullLearning_feasible E hE, J_le_optValue_aux E hE (fullLearning_feasible E hE)⟩, ?_⟩
  refine ⟨fig1EnvTilde 1, fig1t_standing 1 one_pos, ?_⟩
  have hstt := fig1t_standing 1 one_pos
  obtain ⟨hx0, hy0, hz0⟩ := S0_facts 1 one_pos le_rfl
  have hS0sub : (Icc (-(1 + 1) / 2 : ℝ) (1 / 2)) ⊆ stateSpace := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJS0 : (fig1EnvTilde 1).J (Icc (-(1 + 1) / 2) (1 / 2)) = 1 / 4 := by
    rw [fig1t_J, hx0, hy0, hz0, if_pos (by norm_num)]; norm_num
  have hcomp : ∫ θ in stateSpace \ Icc (-(1 + 1) / 2 : ℝ) (1 / 2), (fig1EnvTilde 1).u θ ∂uniformPrior ≤ 0 := by
    have hi : IntegrableOn (fig1EnvTilde 1).u stateSpace uniformPrior :=
      (integrable_u_aux _ hstt).integrableOn
    rw [setIntegral_sdiff measurableSet_Icc hi hS0sub,
      fig1t_intu, fig1t_intu, mx_Θ, my_Θ, mz_Θ, hx0, hy0, hz0]
    norm_num
  have hfeas : (fig1EnvTilde 1).PStarFeasible (Icc (-(1 + 1) / 2) (1 / 2)) :=
    ⟨measurableSet_Icc, hS0sub, fun _ => hcomp⟩
  have := J_le_optValue_aux _ hstt hfeas
  have := fig1t_full_J 1 one_pos
  linarith
