-- Prove2me | solution 1 for PersuasionStopping.theorem_4_primal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:01:11.539122+00:00
-- url     : https://prove2.me/submissions/22bf7152-c080-4a4e-9eca-6e4940b772ca

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model
variable {Θ : Type} [Fintype Θ]

/-- `x_≥(t) = ∫_{τ ≥ t} μ df`. -/
noncomputable def contBeliefGe (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : Θ → ℝ :=
  fun θ => ∫ p in {p : (Θ → ℝ) × ℝ | t ≤ p.2}, p.1 θ ∂f

/-- `∫_{τ ≥ t} U(μ,τ) df`. -/
noncomputable def contValueGe (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  ∫ p in {p : (Θ → ℝ) × ℝ | t ≤ p.2}, M.U p.1 p.2 ∂f

/-- Left limit of the slack: `G(t−) = ∫_{τ ≥ t} U − U(x_≥(t), t)`. -/
noncomputable def slackLeft (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  contValueGe M f t - M.Uhom (contBeliefGe f t) t

/-- Time shift `(μ, τ) ↦ (μ, τ + ε)`. -/
def shiftT (ε : ℝ) (p : (Θ → ℝ) × ℝ) : (Θ → ℝ) × ℝ := (p.1, p.2 + ε)

/-- The perturbation of `f`: on the set `A`, a fraction `a` of the mass is moved `ε` earlier and
a fraction `b` is moved `ε` later; the rest of `f` is unchanged. -/
noncomputable def perturb (f : Measure ((Θ → ℝ) × ℝ)) (A : Set ((Θ → ℝ) × ℝ)) (a b ε : ℝ) :
    Measure ((Θ → ℝ) × ℝ) :=
  f.restrict Aᶜ + ENNReal.ofReal (1 - a - b) • f.restrict A +
    ENNReal.ofReal a • (f.restrict A).map (shiftT (-ε)) +
    ENNReal.ofReal b • (f.restrict A).map (shiftT ε)

end PersuasionStopping.T3


open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model
variable {Θ : Type} [Fintype Θ]

lemma reg_eq_zero_of_sum {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hs : ∑ θ, x θ = 0) : x = 0 := by
  funext θ
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).1 hs θ (Finset.mem_univ _)

lemma reg_sum_pos {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hs : ∑ θ, x θ ≠ 0) : 0 < ∑ θ, x θ :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx i) (Ne.symm hs)

lemma reg_normalize_mem {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hs : ∑ θ, x θ ≠ 0) :
    (∑ θ, x θ)⁻¹ • x ∈ stdSimplex ℝ Θ := by
  have hp := reg_sum_pos hx hs
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hp.le) (hx θ)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs

lemma reg_uhom_of_ne (M : Model Θ) {x : Θ → ℝ} (hs : ∑ θ, x θ ≠ 0) (t : ℝ) :
    M.Uhom x t = (∑ θ, x θ) * M.U ((∑ θ, x θ)⁻¹ • x) t := by
  simp [Uhom, hs]

lemma reg_uhom_zero (M : Model Θ) (t : ℝ) : M.Uhom 0 t = 0 := by simp [Uhom]

lemma reg_uhom_simplex (M : Model Θ) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (t : ℝ) :
    M.Uhom μ t = M.U μ t := by
  rw [reg_uhom_of_ne M (by rw [hμ.2]; norm_num), hμ.2]; simp

lemma uhom_smul (M : Model Θ) (x : Θ → ℝ) (hx : ∀ θ, 0 ≤ x θ) (c : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    M.Uhom (c • x) t = c * M.Uhom x t := by
  by_cases hs : ∑ θ, x θ = 0
  · have := reg_eq_zero_of_sum hx hs; subst this; simp [Uhom]
  rcases hc.eq_or_lt with h0 | hcp
  · subst h0; simp [Uhom]
  have hs' : ∑ θ, (c • x) θ = c * ∑ θ, x θ := by simp [Finset.mul_sum]
  have hne : ∑ θ, (c • x) θ ≠ 0 := by rw [hs']; exact mul_ne_zero hcp.ne' hs
  rw [reg_uhom_of_ne M hne, reg_uhom_of_ne M hs, hs']
  have : (c * ∑ θ, x θ)⁻¹ • (c • x) = (∑ θ, x θ)⁻¹ • x := by
    rw [smul_smul]; congr 1; field_simp
  rw [this]; ring

lemma uhom_convexOn (M : Model Θ) (hM : M.Standing) (t : ℝ) (ht : t ∈ M.T) :
    ConvexOn ℝ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} (fun x => M.Uhom x t) := by
  refine ⟨fun x hx y hy a b ha hb hab θ => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx θ)) (mul_nonneg hb (hy θ))
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hx' : ∀ θ, 0 ≤ x θ := hx
  have hy' : ∀ θ, 0 ≤ y θ := hy
  by_cases hsx : ∑ θ, x θ = 0
  · have := reg_eq_zero_of_sum hx' hsx; subst this
    simp only [smul_zero, zero_add, reg_uhom_zero, mul_zero]
    rw [uhom_smul M y hy' b hb]
  by_cases hsy : ∑ θ, y θ = 0
  · have := reg_eq_zero_of_sum hy' hsy; subst this
    simp only [smul_zero, add_zero, reg_uhom_zero, mul_zero]
    rw [uhom_smul M x hx' a ha]
  set sx := ∑ θ, x θ
  set sy := ∑ θ, y θ
  have hpx : 0 < sx := reg_sum_pos hx' hsx
  have hpy : 0 < sy := reg_sum_pos hy' hsy
  have hssum : ∑ θ, (a • x + b • y) θ = a * sx + b * sy := by
    simp [Finset.sum_add_distrib, Finset.mul_sum, sx, sy]
  have hspos : 0 < a * sx + b * sy := by
    rcases ha.eq_or_lt with h | h
    · subst h; simp at hab; subst hab; simpa using hpy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hpx) (mul_nonneg hb hpy.le)
  set s := a * sx + b * sy
  rw [reg_uhom_of_ne M (by rw [hssum]; exact hspos.ne'), hssum, reg_uhom_of_ne M hsx,
    reg_uhom_of_ne M hsy]
  -- convex combination in the simplex
  have hmx := reg_normalize_mem hx' hsx
  have hmy := reg_normalize_mem hy' hsy
  have hw1 : 0 ≤ a * sx / s := div_nonneg (mul_nonneg ha hpx.le) hspos.le
  have hw2 : 0 ≤ b * sy / s := div_nonneg (mul_nonneg hb hpy.le) hspos.le
  have hw : a * sx / s + b * sy / s = 1 := by rw [← add_div]; exact div_self hspos.ne'
  have hcomb : s⁻¹ • (a • x + b • y) = (a * sx / s) • (sx⁻¹ • x) + (b * sy / s) • (sy⁻¹ • y) := by
    funext θ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
  have hconv := (hM.U_convex t ht).2 hmx hmy hw1 hw2 hw
  simp only [smul_eq_mul] at hconv
  rw [hcomb]
  calc s * M.U ((a * sx / s) • (sx⁻¹ • x) + (b * sy / s) • (sy⁻¹ • y)) t
      ≤ s * (a * sx / s * M.U (sx⁻¹ • x) t + b * sy / s * M.U (sy⁻¹ • y) t) :=
        mul_le_mul_of_nonneg_left hconv hspos.le
    _ = a * (sx * M.U (sx⁻¹ • x) t) + b * (sy * M.U (sy⁻¹ • y) t) := by
        field_simp

lemma uhom_bound (M : Model Θ) (hM : M.Standing) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Θ → ℝ, (∀ θ, 0 ≤ x θ) → ∀ t ∈ M.T, |M.Uhom x t| ≤ C * ∑ θ, x θ := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  refine ⟨max C 0, le_max_right _ _, fun x hx t ht => ?_⟩
  by_cases hs : ∑ θ, x θ = 0
  · rw [reg_eq_zero_of_sum hx hs]; simp [Uhom]
  rw [reg_uhom_of_ne M hs, abs_mul, abs_of_pos (reg_sum_pos hx hs), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (_, t) ⟨reg_normalize_mem hx hs, ht⟩).trans
    (le_max_left _ _)) (reg_sum_pos hx hs).le

lemma uhom_continuousOn (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2) :
    ContinuousOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) ({x | ∀ θ, 0 ≤ x θ} ×ˢ M.T) := by
  set s : Set ((Θ → ℝ) × ℝ) := {x | ∀ θ, 0 ≤ x θ} ×ˢ M.T
  have hsum : Continuous (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ) := by fun_prop
  intro q0 hq0
  by_cases h0 : ∑ θ, q0.1 θ = 0
  · -- at the origin: |Uhom| ≤ C Σx → 0
    have hx0 : q0.1 = 0 := reg_eq_zero_of_sum hq0.1 h0
    obtain ⟨C, hC0, hC⟩ := uhom_bound M hM
    have hval : M.Uhom q0.1 q0.2 = 0 := by rw [hx0]; exact reg_uhom_zero M _
    show Tendsto (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) (𝓝[s] q0) (𝓝 (M.Uhom q0.1 q0.2))
    rw [hval]
    have hT : Tendsto (fun q : (Θ → ℝ) × ℝ => C * ∑ θ, q.1 θ) (𝓝[s] q0) (𝓝 0) := by
      have : Tendsto (fun q : (Θ → ℝ) × ℝ => C * ∑ θ, q.1 θ) (𝓝 q0) (𝓝 (C * ∑ θ, q0.1 θ)) :=
        (continuous_const.mul hsum).tendsto q0
      rw [h0, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.norm_eq_abs]; exact hC q.1 hq.1 q.2 hq.2
  · set s' := s ∩ {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≠ 0}
    have hmem : {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≠ 0} ∈ 𝓝[s] q0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hsum continuous_const).mem_nhds h0)
    rw [← continuousWithinAt_inter' hmem]
    have hg : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => (∑ θ, q.1 θ) *
        M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2) s' q0 := by
      refine (hsum.continuousWithinAt).mul ?_
      have hin : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) s' q0 := by
        refine ContinuousWithinAt.prodMk ?_ continuousWithinAt_snd
        exact ((hsum.continuousWithinAt).inv₀ h0).smul continuousWithinAt_fst
      have hmap : MapsTo (fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) s' M.D :=
        fun q hq => ⟨reg_normalize_mem hq.1.1 hq.2, hq.1.2⟩
      have hU0 : ContinuousWithinAt (Function.uncurry M.U) M.D
          ((∑ θ, q0.1 θ)⁻¹ • q0.1, q0.2) := h2.1 _ (hmap ⟨hq0, h0⟩)
      have hU := ContinuousWithinAt.comp (g := Function.uncurry M.U)
        (f := fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) hU0 hin hmap
      exact hU
    refine hg.congr (fun q hq => reg_uhom_of_ne M hq.2 q.2) (reg_uhom_of_ne M h0 q0.2)

lemma uhom_unifCont (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2) :
    ∀ η > 0, ∃ δ > 0, ∀ x y : Θ → ℝ, (∀ θ, 0 ≤ x θ) → (∀ θ, 0 ≤ y θ) →
      ∑ θ, x θ ≤ 1 → ∑ θ, y θ ≤ 1 → (∀ θ, |x θ - y θ| < δ) →
      ∀ t ∈ M.T, |M.Uhom x t - M.Uhom y t| < η := by
  set K : Set ((Θ → ℝ) × ℝ) := {q | (∀ θ, 0 ≤ q.1 θ) ∧ ∑ θ, q.1 θ ≤ 1 ∧ q.2 ∈ M.T}
  have hKsub : K ⊆ (Icc (0 : Θ → ℝ) 1) ×ˢ Icc 0 M.Tbar := by
    intro q hq
    refine ⟨⟨fun θ => hq.1 θ, fun θ => ?_⟩, hq.2.2⟩
    have := Finset.single_le_sum (f := q.1) (fun i _ => hq.1 i) (Finset.mem_univ θ)
    exact this.trans hq.2.1
  have hKcl : IsClosed K := by
    have e : K = (⋂ θ, {q : (Θ → ℝ) × ℝ | 0 ≤ q.1 θ}) ∩
        ({q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≤ 1} ∩ (Prod.snd ⁻¹' M.T)) := by
      ext q; simp [K]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun θ => isClosed_le continuous_const
        ((continuous_apply θ).comp continuous_fst)
    · exact isClosed_le (continuous_finsetSum _ fun θ _ =>
        (continuous_apply θ).comp continuous_fst) continuous_const
    · exact isClosed_Icc.preimage continuous_snd
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKcl hKsub
  have hcont : ContinuousOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) K :=
    (uhom_continuousOn M hM h2).mono fun q hq => ⟨hq.1, hq.2.2⟩
  have hu := hK.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hu
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := hu η hη
  refine ⟨δ, hδ, fun x y hx hy hsx hsy hxy t ht => ?_⟩
  have := hδ' (x, t) ⟨hx, hsx, ht⟩ (y, t) ⟨hy, hsy, ht⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_pi_lt_iff hδ]
    intro θ; rw [Real.dist_eq]; exact hxy θ)
  rwa [Real.dist_eq] at this

section Integrals
variable (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ))

lemma reg_ae_D (hf : M.InDeltaMu0 f) : ∀ᵐ p ∂f, p ∈ M.D := by
  rw [ae_iff]; simpa [Set.compl_def] using hf.2.1

lemma reg_ae_simplex (hf : M.InDeltaMu0 f) : ∀ᵐ p ∂f, p.1 ∈ stdSimplex ℝ Θ := by
  filter_upwards [reg_ae_D M f hf] with p hp using hp.1

lemma reg_integrable_bdd (hf : M.InDeltaMu0 f) (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ᵐ p ∂f, |g p| ≤ B) : Integrable g f := by
  have := hf.1
  exact Integrable.of_bound hg.aestronglyMeasurable B (by simpa [Real.norm_eq_abs] using hB)

lemma reg_coord_bdd (hf : M.InDeltaMu0 f) (θ : Θ) : ∀ᵐ p ∂f, |p.1 θ| ≤ 1 := by
  filter_upwards [reg_ae_simplex M f hf] with p hp
  have := mem_Icc_of_mem_stdSimplex hp θ
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma reg_meas_coord (θ : Θ) : Measurable (fun p : (Θ → ℝ) × ℝ => p.1 θ) :=
  (measurable_pi_apply θ).comp measurable_fst

lemma reg_integrable_coord (hf : M.InDeltaMu0 f) (θ : Θ) :
    Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) f :=
  reg_integrable_bdd M f hf _ (reg_meas_coord θ) 1 (reg_coord_bdd M f hf θ)

lemma reg_U_bdd (hM : M.Standing) (hf : M.InDeltaMu0 f) :
    ∃ C, ∀ᵐ p ∂f, |M.U p.1 p.2| ≤ C := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  exact ⟨C, by filter_upwards [reg_ae_D M f hf] with p hp using hC p hp⟩

lemma reg_meas_U (hM : M.Standing) : Measurable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) :=
  hM.U_meas

/-- Nonnegativity and total mass of `∫_S μ df` for a measurable set `S`. -/
lemma reg_setBelief (hf : M.InDeltaMu0 f) (S : Set ((Θ → ℝ) × ℝ)) :
    (∀ θ, 0 ≤ ∫ p in S, p.1 θ ∂f) ∧ ∑ θ, (∫ p in S, p.1 θ ∂f) ≤ 1 := by
  have := hf.1
  have hs := reg_ae_simplex M f hf
  refine ⟨fun θ => integral_nonneg_of_ae (ae_restrict_of_ae (by
    filter_upwards [hs] with p hp using hp.1 θ)), ?_⟩
  rw [← integral_finsetSum _ (fun θ _ => (reg_integrable_coord M f hf θ).integrableOn)]
  have hsum1 : ∀ᵐ p ∂f, ∑ θ, p.1 θ = 1 := by filter_upwards [hs] with p hp using hp.2
  have hint : Integrable (fun p : (Θ → ℝ) × ℝ => ∑ θ, p.1 θ) f :=
    integrable_finsetSum _ fun θ _ => reg_integrable_coord M f hf θ
  have hnn : 0 ≤ᵐ[f] (fun p : (Θ → ℝ) × ℝ => ∑ θ, p.1 θ) := by
    filter_upwards [hs] with p hp
    exact Finset.sum_nonneg fun θ _ => hp.1 θ
  calc ∫ p in S, ∑ θ, p.1 θ ∂f ≤ ∫ p, ∑ θ, p.1 θ ∂f := setIntegral_le_integral hint hnn
    _ = ∫ p, (1 : ℝ) ∂f := integral_congr_ae hsum1
    _ = 1 := by simp

end Integrals

lemma contBelief_nonneg (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : (∀ θ, 0 ≤ contBelief f t θ) ∧ ∑ θ, contBelief f t θ ≤ 1 :=
  reg_setBelief M f hf _

lemma contBeliefGe_nonneg (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : (∀ θ, 0 ≤ contBeliefGe f t θ) ∧ ∑ θ, contBeliefGe f t θ ≤ 1 :=
  reg_setBelief M f hf _

/-- Right limit of `∫_{τ > s} g`. -/
lemma reg_tendsto_right (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ᵐ p ∂f, |g p| ≤ B) (t : ℝ) :
    Tendsto (fun s => ∫ p in {p : (Θ → ℝ) × ℝ | s < p.2}, g p ∂f) (𝓝[Ici t] t)
      (𝓝 (∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, g p ∂f)) := by
  have := hf.1
  have hm : ∀ s : ℝ, MeasurableSet {p : (Θ → ℝ) × ℝ | s < p.2} :=
    fun s => measurableSet_lt measurable_const measurable_snd
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const B) ?_
  · exact Eventually.of_forall fun s => (hg.indicator (hm s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [hB] with p hp
    rw [Real.norm_eq_abs]
    by_cases h : s < p.2 <;> simp [Set.indicator, h, hp, (abs_nonneg _).trans hp]
  · refine Eventually.of_forall fun p => ?_
    by_cases h : t < p.2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
      simp [Set.indicator, h, show s < p.2 from hs]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : ¬ s < p.2 := fun h' => h (lt_of_le_of_lt hs h')
      simp [Set.indicator, h, this]

/-- Left limit of `∫_{τ > s} g`, which is `∫_{τ ≥ t} g`. -/
lemma reg_tendsto_left (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ᵐ p ∂f, |g p| ≤ B) (t : ℝ) :
    Tendsto (fun s => ∫ p in {p : (Θ → ℝ) × ℝ | s < p.2}, g p ∂f) (𝓝[<] t)
      (𝓝 (∫ p in {p : (Θ → ℝ) × ℝ | t ≤ p.2}, g p ∂f)) := by
  have := hf.1
  have hm : ∀ s : ℝ, MeasurableSet {p : (Θ → ℝ) × ℝ | s < p.2} :=
    fun s => measurableSet_lt measurable_const measurable_snd
  have hm' : MeasurableSet {p : (Θ → ℝ) × ℝ | t ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  simp_rw [← integral_indicator (hm _), ← integral_indicator hm']
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const B) ?_
  · exact Eventually.of_forall fun s => (hg.indicator (hm s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [hB] with p hp
    rw [Real.norm_eq_abs]
    by_cases h : s < p.2 <;> simp [Set.indicator, h, hp, (abs_nonneg _).trans hp]
  · refine Eventually.of_forall fun p => ?_
    by_cases h : t ≤ p.2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : s < p.2 := lt_of_lt_of_le hs h
      simp [Set.indicator, h, this]
    · push Not at h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
      have : ¬ s < p.2 := not_lt.2 (le_of_lt hs)
      have h' : ¬ t ≤ p.2 := not_le.2 h
      simp [Set.indicator, h', this]

lemma contBelief_rightCont (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : ContinuousWithinAt (contBelief f) (Ici t) t := by
  rw [ContinuousWithinAt, tendsto_pi_nhds]
  intro θ
  exact reg_tendsto_right M f hf _ (reg_meas_coord θ) 1 (reg_coord_bdd M f hf θ) t

lemma contBelief_leftLim (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : Tendsto (contBelief f) (𝓝[<] t) (𝓝 (contBeliefGe f t)) := by
  rw [tendsto_pi_nhds]
  intro θ
  exact reg_tendsto_left M f hf _ (reg_meas_coord θ) 1 (reg_coord_bdd M f hf θ) t

lemma slack_rightCont (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ M.Tint) :
    ContinuousWithinAt (M.slack f) (Ici t) t := by
  obtain ⟨C, hC⟩ := reg_U_bdd M f hM hf
  have hV : Tendsto (M.contValue f) (𝓝[Ici t] t) (𝓝 (M.contValue f t)) :=
    reg_tendsto_right M f hf _ (reg_meas_U M hM) C hC t
  have hx : Tendsto (fun s => (contBelief f s, s)) (𝓝[Ici t] t)
      (𝓝[{x | ∀ θ, 0 ≤ x θ} ×ˢ M.T] (contBelief f t, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(contBelief_rightCont M f hf t).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hs'
    exact ⟨(contBelief_nonneg M f hf s).1, ⟨ht.1.trans hs, le_of_lt hs'⟩⟩
  have hU := ((uhom_continuousOn M hM h2) (contBelief f t, t) ⟨(contBelief_nonneg M f hf t).1,
    ⟨ht.1, ht.2.le⟩⟩).tendsto.comp hx
  exact hV.sub hU

lemma slack_leftLim (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ Ioc 0 M.Tbar) :
    Tendsto (M.slack f) (𝓝[<] t) (𝓝 (slackLeft M f t)) := by
  obtain ⟨C, hC⟩ := reg_U_bdd M f hM hf
  have hV : Tendsto (M.contValue f) (𝓝[<] t) (𝓝 (contValueGe M f t)) :=
    reg_tendsto_left M f hf _ (reg_meas_U M hM) C hC t
  have hx : Tendsto (fun s => (contBelief f s, s)) (𝓝[<] t)
      (𝓝[{x | ∀ θ, 0 ≤ x θ} ×ˢ M.T] (contBeliefGe f t, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(contBelief_leftLim M f hf t).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)]
      with s hs hs'
    exact ⟨(contBelief_nonneg M f hf s).1, ⟨le_of_lt hs', (le_of_lt hs).trans ht.2⟩⟩
  have hU := ((uhom_continuousOn M hM h2) (contBeliefGe f t, t) ⟨(contBeliefGe_nonneg M f hf t).1,
    ⟨ht.1.le, ht.2⟩⟩).tendsto.comp hx
  exact hV.sub hU

/-- If no mass stops in `(a, b)`, the slack is nondecreasing on `[a, b)`. -/
lemma slack_mono_of_null (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (a b : ℝ) (hnull : f {p | p.2 ∈ Ioo a b} = 0) (t t' : ℝ)
    (hat : a ≤ t) (htt' : t ≤ t') (ht'b : t' < b) (ht : t ∈ M.T) (ht' : t' ∈ M.T) :
    M.slack f t ≤ M.slack f t' := by
  have hae : {p : (Θ → ℝ) × ℝ | t < p.2} =ᵐ[f] {p : (Θ → ℝ) × ℝ | t' < p.2} := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun p hp => ?_) hnull
      simp only [mem_diff, mem_setOf_eq, not_lt] at hp
      exact ⟨lt_of_le_of_lt hat hp.1, lt_of_le_of_lt hp.2 ht'b⟩
    · have : {p : (Θ → ℝ) × ℝ | t' < p.2} \ {p | t < p.2} = ∅ := by
        ext p; simp only [mem_diff, mem_setOf_eq, not_lt, mem_empty_iff_false, iff_false,
          not_and, not_le]; intro h; exact lt_of_le_of_lt htt' h
      rw [this, measure_empty]
  have hB : contBelief f t = contBelief f t' := by
    funext θ; exact setIntegral_congr_set hae
  have hV : M.contValue f t = M.contValue f t' := setIntegral_congr_set hae
  unfold slack
  rw [hB, hV]
  have hx := (contBelief_nonneg M f hf t').1
  suffices M.Uhom (contBelief f t') t' ≤ M.Uhom (contBelief f t') t by linarith
  by_cases hs : ∑ θ, contBelief f t' θ = 0
  · simp [Uhom, hs]
  rw [reg_uhom_of_ne M hs, reg_uhom_of_ne M hs]
  exact mul_le_mul_of_nonneg_left (hM.U_antitone _ (reg_normalize_mem hx hs) ht ht' htt')
    (reg_sum_pos hx hs).le

lemma reg_D_closed (M : Model Θ) : IsClosed M.D :=
  (isClosed_stdSimplex ℝ Θ).prod isClosed_Icc

lemma reg_support_mem_D (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    {p : (Θ → ℝ) × ℝ} (hp : InSupport f p) : p ∈ M.D := by
  by_contra h
  have := hp _ ((reg_D_closed M).isOpen_compl.mem_nhds h)
  rw [hf.2.1] at this; exact lt_irrefl _ this

lemma reg_inSupport_iff (f : Measure ((Θ → ℝ) × ℝ)) (p : (Θ → ℝ) × ℝ) :
    InSupport f p ↔ p ∈ f.support := (Measure.mem_support_iff_forall p).symm

/-- Nothing continues after `t̄`, so `G(t̄) = 0`; and `t̄ ∈ T`. -/
lemma supTime_props (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) :
    Model.supTime f ∈ M.T ∧ f {p | Model.supTime f < p.2} = 0 ∧
      M.slack f (Model.supTime f) = 0 := by
  have := hf.1
  set S := {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)}
  have hST : S ⊆ M.T := by
    rintro t ⟨μ, hμ⟩; exact (reg_support_mem_D M f hf hμ).2
  have hne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty] at hS
    have hsupp : f.support = ∅ := by
      ext p; simp only [mem_empty_iff_false, iff_false]
      intro hp
      have : p.2 ∈ S := ⟨p.1, (reg_inSupport_iff f _).2 hp⟩
      rw [hS] at this; exact this
    have h0 := Measure.measure_compl_support (μ := f)
    rw [hsupp, compl_empty, measure_univ] at h0
    exact one_ne_zero h0
  have hbdd : BddAbove S := ⟨M.Tbar, fun t ht => (hST ht).2⟩
  have hmem : Model.supTime f ∈ M.T := by
    obtain ⟨s0, hs0⟩ := hne
    exact ⟨(hST hs0).1.trans (le_csSup hbdd hs0), csSup_le ⟨s0, hs0⟩ fun t ht => (hST ht).2⟩
  have hnull : f {p | Model.supTime f < p.2} = 0 := by
    refine measure_mono_null (fun p hp => ?_) (Measure.measure_compl_support (μ := f))
    intro hsup
    have : p.2 ∈ S := ⟨p.1, (reg_inSupport_iff f _).2 hsup⟩
    exact absurd (le_csSup hbdd this) (not_le.2 hp)
  refine ⟨hmem, hnull, ?_⟩
  have hr : f.restrict {p : (Θ → ℝ) × ℝ | Model.supTime f < p.2} = 0 :=
    Measure.restrict_eq_zero.2 hnull
  have hB : contBelief f (Model.supTime f) = 0 := by
    funext θ; simp [contBelief, hr]
  simp [slack, contValue, hr, hB, Uhom]

lemma null_of_gt_supTime (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) : f {p | p.2 < 0} = 0 ∧ f {p | M.Tbar < p.2} = 0 := by
  constructor
  · refine measure_mono_null (t := M.Dᶜ) (fun p hp => ?_) hf.2.1
    intro hD; exact absurd hD.2.1 (not_le.2 hp)
  · refine measure_mono_null (t := M.Dᶜ) (fun p hp => ?_) hf.2.1
    intro hD; exact absurd hD.2.2 (not_le.2 hp)

lemma reg_uhom_subadd (M : Model Θ) (hM : M.Standing) (t : ℝ) (ht : t ∈ M.T) (x y : Θ → ℝ)
    (hx : ∀ θ, 0 ≤ x θ) (hy : ∀ θ, 0 ≤ y θ) : M.Uhom (x + y) t ≤ M.Uhom x t + M.Uhom y t := by
  have hc := (uhom_convexOn M hM t ht).2 (show x ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} from hx)
    (show y ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} from hy) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : ∀ θ, 0 ≤ ((1/2 : ℝ) • x + (1/2 : ℝ) • y) θ := fun θ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx θ, hy θ]
  have e : x + y = (2 : ℝ) • ((1/2 : ℝ) • x + (1/2 : ℝ) • y) := by
    funext θ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, uhom_smul M _ hmid 2 (by norm_num)]
  linarith

/-- Jensen's inequality on the simplex for a bounded measurable convex function, without any
continuity assumption: shrink towards the mean into a compact piece of the face of the mean,
where a bounded convex function is Lipschitz. -/
lemma reg_jensen {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] [NeZero ν]
    (F : α → Θ → ℝ) (hF : ∀ᵐ a ∂ν, F a ∈ stdSimplex ℝ Θ) (hFm : Measurable F)
    (g : (Θ → ℝ) → ℝ) (hg : ConvexOn ℝ (stdSimplex ℝ Θ) g) (C : ℝ)
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |g μ| ≤ C) (hgm : Measurable g) :
    g (⨍ a, F a ∂ν) ≤ ⨍ a, g (F a) ∂ν := by
  have hFb : ∀ᵐ a ∂ν, ‖F a‖ ≤ 1 := by
    filter_upwards [hF] with a ha
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun θ => ?_
    have := mem_Icc_of_mem_stdSimplex ha θ
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hFi : Integrable F ν := Integrable.of_bound hFm.aestronglyMeasurable 1 hFb
  have hFiθ : ∀ θ, Integrable (fun a => F a θ) ν := fun θ => hFi.eval θ
  set n := ⨍ a, F a ∂ν with hn
  have hnS : n ∈ stdSimplex ℝ Θ :=
    Convex.average_mem (convex_stdSimplex ℝ Θ) (isClosed_stdSimplex ℝ Θ) hF hFi
  have hm0 : 0 < ν.real univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hnθ : ∀ θ, n θ = (ν.real univ)⁻¹ * ∫ a, F a θ ∂ν := by
    intro θ; rw [hn, average_eq, Pi.smul_apply, eval_integral hFiθ, smul_eq_mul]
  -- the face of `n`
  have hface : ∀ θ, n θ = 0 → ∀ᵐ a ∂ν, F a θ = 0 := by
    intro θ h0
    have hint : ∫ a, F a θ ∂ν = 0 := by
      rw [hnθ] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (inv_ne_zero hm0.ne')
      · exact h
    have hnn : 0 ≤ᵐ[ν] fun a => F a θ := by filter_upwards [hF] with a ha using ha.1 θ
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (hFiθ θ)).1 hint
  have hface' : ∀ᵐ a ∂ν, ∀ θ, n θ = 0 → F a θ = 0 := by
    rw [ae_all_iff]; intro θ
    by_cases h0 : n θ = 0
    · filter_upwards [hface θ h0] with a ha _ using ha
    · exact Eventually.of_forall fun a h => absurd h h0
  -- δ0
  set S := Finset.univ.filter (fun θ => 0 < n θ)
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have : ∀ θ, n θ = 0 := fun θ => by
      have h1 := hnS.1 θ
      by_contra h2
      have : θ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne h1 (Ne.symm h2)⟩
      rw [hS] at this; simp at this
    have h2 := hnS.2
    rw [Finset.sum_eq_zero (fun θ _ => this θ)] at h2; norm_num at h2
  set δ0 := S.inf' hSne (fun θ => n θ / 2)
  have hδ0 : 0 < δ0 := by
    rw [Finset.lt_inf'_iff]; intro θ hθ
    exact half_pos (Finset.mem_filter.1 hθ).2
  have hδ0le : ∀ θ, 0 < n θ → δ0 ≤ n θ / 2 := fun θ hθ =>
    Finset.inf'_le (fun θ => n θ / 2) (Finset.mem_filter.2 ⟨Finset.mem_univ θ, hθ⟩)
  set K := {μ : Θ → ℝ | μ ∈ stdSimplex ℝ Θ ∧ ∀ θ, n θ / 2 ≤ μ θ ∧ (n θ = 0 → μ θ = 0)}
  have hKS : K ⊆ stdSimplex ℝ Θ := fun μ hμ => hμ.1
  have hKconv : Convex ℝ K := by
    intro μ hμ ν' hν a b ha hb hab
    refine ⟨convex_stdSimplex ℝ Θ hμ.1 hν.1 ha hb hab, fun θ => ⟨?_, fun h => ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := (hμ.2 θ).1; have h2 := (hν.2 θ).1
      have e : a * (n θ / 2) + b * (n θ / 2) = n θ / 2 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    · simp [(hμ.2 θ).2 h, (hν.2 θ).2 h]
  have hKcl : IsClosed K := by
    have e : K = stdSimplex ℝ Θ ∩ ⋂ θ, ({μ : Θ → ℝ | n θ / 2 ≤ μ θ} ∩
        {μ : Θ → ℝ | n θ = 0 → μ θ = 0}) := by
      ext μ; simp [K]
    rw [e]
    refine (isClosed_stdSimplex ℝ Θ).inter (isClosed_iInter fun θ => ?_)
    refine (isClosed_le continuous_const (continuous_apply θ)).inter ?_
    by_cases h : n θ = 0
    · simp only [h, true_implies]; exact isClosed_eq (continuous_apply θ) continuous_const
    · simp only [h, false_implies, setOf_true]; exact isClosed_univ
  -- Lipschitz bound on `K`
  have hlip : ∀ a ∈ K, ∀ b ∈ K, g b - g a ≤ (2 * C / δ0) * dist a b := by
    intro a ha b hb
    set d := dist a b
    rcases (dist_nonneg : 0 ≤ d).eq_or_lt with hd | hd
    · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha.1)
      have : a = b := dist_eq_zero.1 hd.symm
      subst this; rw [sub_self]
      exact mul_nonneg (div_nonneg (by linarith) hδ0.le) dist_nonneg
    set s := δ0 / d
    have hs : 0 < s := div_pos hδ0 hd
    set z := b + s • (b - a)
    have hcoord : ∀ θ, |b θ - a θ| ≤ d := fun θ => by
      rw [← Real.dist_eq, dist_comm]; exact dist_le_pi_dist a b θ
    have hz : z ∈ stdSimplex ℝ Θ := by
      refine ⟨fun θ => ?_, ?_⟩
      · simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases h0 : n θ = 0
        · rw [(ha.2 θ).2 h0, (hb.2 θ).2 h0]; simp
        · have hpos : 0 < n θ := lt_of_le_of_ne (hnS.1 θ) (Ne.symm h0)
          have h1 : δ0 ≤ b θ := (hδ0le θ hpos).trans (hb.2 θ).1
          have h2 := neg_abs_le (b θ - a θ)
          have h3 := hcoord θ
          have : s * d = δ0 := div_mul_cancel₀ δ0 hd.ne'
          nlinarith
      · simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha.1.2, hb.1.2]
        ring
    have hcomb : b = (1 / (1 + s)) • z + (s / (1 + s)) • a := by
      funext θ; simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; ring
    have hconv := hg.2 hz ha.1 (by positivity : (0:ℝ) ≤ 1 / (1 + s))
      (by positivity : (0:ℝ) ≤ s / (1 + s)) (by field_simp)
    rw [← hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hgz := abs_le.1 (hC z hz)
    have hga := abs_le.1 (hC a ha.1)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha.1)
    have key : g b - g a ≤ 1 / (1 + s) * (2 * C) := by
      have : g b - g a ≤ 1 / (1 + s) * (g z - g a) := by
        have e : s / (1 + s) = 1 - 1 / (1 + s) := by field_simp; ring
        rw [e] at hconv; nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc g b - g a ≤ 1 / (1 + s) * (2 * C) := key
      _ ≤ 1 / s * (2 * C) := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hs (by linarith)) (by positivity)
      _ = 2 * C / δ0 * d := by simp only [s]; field_simp
  have hcontK : ContinuousOn g K := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC n hnS)
    intro b hb
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (2 * C / δ0 + 1), by positivity, fun a ha had => ?_⟩
    have hL : 0 ≤ 2 * C / δ0 := by positivity
    rw [Real.dist_eq, abs_lt]
    have h1 := hlip a ha b hb
    have h2 := hlip b hb a ha
    rw [dist_comm] at h2
    have hd : dist a b * (2 * C / δ0 + 1) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at had
    have hd0 := dist_nonneg (x := a) (y := b)
    constructor <;> nlinarith
  -- shrink map
  set φ : α → Θ → ℝ := fun a => (1/2 : ℝ) • F a + (1/2 : ℝ) • n
  have hφK : ∀ᵐ a ∂ν, φ a ∈ K := by
    filter_upwards [hF, hface'] with a ha hfa
    refine ⟨convex_stdSimplex ℝ Θ ha hnS (by norm_num) (by norm_num) (by norm_num),
      fun θ => ⟨?_, fun h => ?_⟩⟩
    · simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [ha.1 θ]
    · simp [φ, h, hfa θ h]
  have hφm : Measurable φ := by simp only [φ]; fun_prop
  have hφi : Integrable φ ν := by
    show Integrable (fun a => (1/2 : ℝ) • F a + (1/2 : ℝ) • n) ν
    exact (hFi.smul (1/2 : ℝ)).add (integrable_const _)
  have hgφi : Integrable (g ∘ φ) ν := by
    refine Integrable.of_bound (hgm.comp hφm).aestronglyMeasurable C ?_
    filter_upwards [hφK] with a ha
    rw [Real.norm_eq_abs]; exact hC _ (hKS ha)
  have hgFi : Integrable (fun a => g (F a)) ν := by
    refine Integrable.of_bound (hgm.comp hFm).aestronglyMeasurable C ?_
    filter_upwards [hF] with a ha
    rw [Real.norm_eq_abs]; exact hC _ ha
  have hJ := hg.subset hKS hKconv |>.map_average_le hcontK hKcl hφK hφi hgφi
  have havφ : ⨍ a, φ a ∂ν = n := by
    have hn' : n = (ν.real univ)⁻¹ • ∫ a, F a ∂ν := by rw [hn, average_eq]
    show ⨍ a, ((1/2 : ℝ) • F a + (1/2 : ℝ) • n) ∂ν = n
    have hi1 : Integrable (fun a => (1/2 : ℝ) • F a) ν := hFi.smul (1/2 : ℝ)
    rw [average_eq, integral_add hi1 (integrable_const _), integral_smul, integral_const]
    funext θ
    have hθ := congrFun hn' θ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hθ ⊢
    rw [hθ]; field_simp; ring
  rw [havφ] at hJ
  have hle : ∀ᵐ a ∂ν, g (φ a) ≤ (1/2) * g (F a) + (1/2) * g n := by
    filter_upwards [hF] with a ha
    have := hg.2 ha hnS (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa [φ, smul_eq_mul] using this
  have hmono : ⨍ a, g (φ a) ∂ν ≤ ⨍ a, ((1/2) * g (F a) + (1/2) * g n) ∂ν := by
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hgφi
      ((hgFi.const_mul _).add (integrable_const _)) hle) (inv_nonneg.2 hm0.le)
  have hsplit : ⨍ a, ((1/2) * g (F a) + (1/2) * g n) ∂ν =
      (1/2) * ⨍ a, g (F a) ∂ν + (1/2) * g n := by
    rw [average_eq, average_eq, integral_add (hgFi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have : g n ≤ (1/2) * ⨍ a, g (F a) ∂ν + (1/2) * g n := by
    have := hJ.trans hmono; rwa [hsplit] at this
  linarith

/-- Jensen for the homogeneous extension: `U(∫_E μ df, t) ≤ ∫_E U(μ, t) df`. -/
lemma reg_uhom_setIntegral_le (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ M.T) (E : Set ((Θ → ℝ) × ℝ)) :
    M.Uhom (fun θ => ∫ p in E, p.1 θ ∂f) t ≤ ∫ p in E, M.U p.1 t ∂f := by
  have := hf.1
  set ν := f.restrict E
  by_cases h0 : ν = 0
  · have hz : (fun θ => ∫ p in E, p.1 θ ∂f) = 0 := by
      funext θ; show ∫ p, p.1 θ ∂ν = 0; rw [h0]; simp
    have hz' : ∫ p in E, M.U p.1 t ∂f = 0 := by
      show ∫ p, M.U p.1 t ∂ν = 0; rw [h0]; simp
    rw [hz, hz', reg_uhom_zero]
  have : NeZero ν := ⟨h0⟩
  obtain ⟨C, hC⟩ := hM.U_bdd
  have hF : ∀ᵐ p ∂ν, p.1 ∈ stdSimplex ℝ Θ := ae_restrict_of_ae (reg_ae_simplex M f hf)
  have hgm : Measurable (fun μ : Θ → ℝ => M.U μ t) :=
    hM.U_meas.comp (measurable_id.prodMk measurable_const)
  have hJ := reg_jensen ν (fun p : (Θ → ℝ) × ℝ => p.1) hF measurable_fst
    (fun μ => M.U μ t) (hM.U_convex t ht) C (fun μ hμ => hC (μ, t) ⟨hμ, ht⟩) hgm
  have hm0 : 0 < ν.real univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hcoord : ∀ θ, Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) ν := fun θ =>
    (reg_integrable_coord M f hf θ).integrableOn
  have hFi : Integrable (fun p : (Θ → ℝ) × ℝ => p.1) ν := Integrable.of_eval hcoord
  have havS : ⨍ p, p.1 ∂ν ∈ stdSimplex ℝ Θ :=
    Convex.average_mem (convex_stdSimplex ℝ Θ) (isClosed_stdSimplex ℝ Θ) hF hFi
  have hx : (fun θ => ∫ p in E, p.1 θ ∂f) = ν.real univ • ⨍ p, p.1 ∂ν := by
    funext θ
    rw [average_eq, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul, eval_integral hcoord]
  have hint : ∫ p in E, M.U p.1 t ∂f = ν.real univ * ⨍ p, M.U p.1 t ∂ν := by
    rw [average_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
  rw [hx, uhom_smul M _ havS.1 _ hm0.le, reg_uhom_simplex M havS, hint]
  exact mul_le_mul_of_nonneg_left hJ hm0.le

/-- `G(t) ≤ G(t−)`: stopping can only decrease the slack. -/
lemma slack_le_slackLeft (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ M.T) : M.slack f t ≤ slackLeft M f t := by
  set E := {p : (Θ → ℝ) × ℝ | p.2 = t}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd measurable_const
  have hgt : MeasurableSet {p : (Θ → ℝ) × ℝ | t < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hunion : {p : (Θ → ℝ) × ℝ | t ≤ p.2} = {p | t < p.2} ∪ E := by
    ext p; simp only [mem_setOf_eq, mem_union, E]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  have hdisj : Disjoint {p : (Θ → ℝ) × ℝ | t < p.2} E := by
    rw [Set.disjoint_left]; intro p hp hpE
    simp only [mem_setOf_eq, E] at hp hpE; rw [hpE] at hp; exact lt_irrefl _ hp
  obtain ⟨C, hC⟩ := reg_U_bdd M f hM hf
  have hUi : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) f :=
    reg_integrable_bdd M f hf _ (reg_meas_U M hM) C hC
  set xe : Θ → ℝ := fun θ => ∫ p in E, p.1 θ ∂f
  have hB : contBeliefGe f t = contBelief f t + xe := by
    funext θ
    simp only [contBeliefGe, contBelief, Pi.add_apply, xe]
    rw [hunion, setIntegral_union hdisj hE (reg_integrable_coord M f hf θ).integrableOn
      (reg_integrable_coord M f hf θ).integrableOn]
  have hV : contValueGe M f t = M.contValue f t + ∫ p in E, M.U p.1 t ∂f := by
    simp only [contValueGe, contValue]
    rw [hunion, setIntegral_union hdisj hE hUi.integrableOn hUi.integrableOn]
    congr 1
    refine setIntegral_congr_fun hE fun p hp => ?_
    simp only [mem_setOf_eq, E] at hp; rw [hp]
  have hxe : ∀ θ, 0 ≤ xe θ := (reg_setBelief M f hf E).1
  have hsub := reg_uhom_subadd M hM t ht (contBelief f t) xe (contBelief_nonneg M f hf t).1 hxe
  have hJ := reg_uhom_setIntegral_le M hM f hf t ht E
  unfold slackLeft slack
  rw [hB, hV]
  linarith

end PersuasionStopping.T3

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model
variable {Θ : Type} [Fintype Θ]

section PERT
variable (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (A : Set ((Θ → ℝ) × ℝ)) (a b ε : ℝ)

/-- Standing hypotheses of the perturbation: `A` measurable, the times of `A` lie in
`[ε, Tbar − ε]` up to the `D`-membership of `f`, weights admissible. -/
structure PertOK : Prop where
  hf : M.InDeltaMu0 f
  hA : MeasurableSet A
  hAD : A ⊆ M.D
  hε : 0 ≤ ε
  hAT : ∀ p ∈ A, ε ≤ p.2 ∧ p.2 + ε ≤ M.Tbar
  ha : 0 ≤ a
  hb : 0 ≤ b
  hab : a + b ≤ 1

lemma pert_measurable_shiftT (c : ℝ) : Measurable (shiftT (Θ := Θ) c) :=
  measurable_fst.prodMk (measurable_snd.add_const c)

lemma pert_measurableSet_D : MeasurableSet M.D :=
  (isClosed_stdSimplex ℝ Θ).measurableSet.prod measurableSet_Icc

variable {M f A a b ε}

lemma pert_shift_mem (h : PertOK M f A a b ε) {p : (Θ → ℝ) × ℝ} (hp : p ∈ A) :
    shiftT (-ε) p ∈ M.D ∧ shiftT ε p ∈ M.D := by
  have hD := h.hAD hp
  have hT := h.hAT p hp
  refine ⟨⟨hD.1, ?_, ?_⟩, ⟨hD.1, ?_, ?_⟩⟩ <;> simp only [shiftT] <;>
    linarith [hD.2.1, hD.2.2, h.hε]

lemma pert_integrable (h : PertOK M f A a b ε) (g : (Θ → ℝ) × ℝ → ℝ)
    (hg : Measurable g) (hgb : ∃ C, ∀ p ∈ M.D, |g p| ≤ C) : Integrable g f := by
  obtain ⟨C, hC⟩ := hgb
  haveI := h.hf.1
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  have h0 : ∀ᵐ p ∂f, p ∈ M.D := by
    rw [ae_iff]; simpa [Set.compl_def] using h.hf.2.1
  filter_upwards [h0] with p hp
  simpa [Real.norm_eq_abs] using hC p hp

lemma pert_integrable_shift (h : PertOK M f A a b ε) (g : (Θ → ℝ) × ℝ → ℝ)
    (hg : Measurable g) (hgb : ∃ C, ∀ p ∈ M.D, |g p| ≤ C) (c : ℝ) (hc : c = ε ∨ c = -ε) :
    Integrable (g ∘ shiftT c) (f.restrict A) := by
  obtain ⟨C, hC⟩ := hgb
  haveI := h.hf.1
  refine Integrable.of_bound (hg.comp (pert_measurable_shiftT c)).aestronglyMeasurable C ?_
  refine ae_restrict_of_forall_mem h.hA fun p hp => ?_
  have := pert_shift_mem h hp
  rcases hc with rfl | rfl
  · simpa [Real.norm_eq_abs] using hC _ this.2
  · simpa [Real.norm_eq_abs] using hC _ this.1

variable (M f A a b ε)

lemma integral_perturb (hM : M.Standing) (h : PertOK M f A a b ε) (g : (Θ → ℝ) × ℝ → ℝ)
    (hg : Measurable g) (hgb : ∃ C, ∀ p ∈ M.D, |g p| ≤ C) :
    ∫ p, g p ∂(perturb f A a b ε) = ∫ p, g p ∂f +
      ∫ p in A, (a * g (shiftT (-ε) p) + b * g (shiftT ε p) - (a + b) * g p) ∂f := by
  have hI := pert_integrable h g hg hgb
  have hIA : Integrable g (f.restrict A) := hI.restrict
  have hIAc : Integrable g (f.restrict Aᶜ) := hI.restrict
  have hIm : Integrable (g ∘ shiftT (-ε)) (f.restrict A) :=
    pert_integrable_shift h g hg hgb (-ε) (Or.inr rfl)
  have hIp : Integrable (g ∘ shiftT ε) (f.restrict A) :=
    pert_integrable_shift h g hg hgb ε (Or.inl rfl)
  have hMm : Integrable g ((f.restrict A).map (shiftT (-ε))) :=
    (integrable_map_measure hg.aestronglyMeasurable
      (pert_measurable_shiftT (-ε)).aemeasurable).2 hIm
  have hMp : Integrable g ((f.restrict A).map (shiftT ε)) :=
    (integrable_map_measure hg.aestronglyMeasurable
      (pert_measurable_shiftT ε).aemeasurable).2 hIp
  have hab1 : 0 ≤ 1 - a - b := by linarith [h.hab]
  unfold perturb
  rw [integral_add_measure (((hIAc.add_measure (hIA.smul_measure ENNReal.ofReal_ne_top))).add_measure
      (hMm.smul_measure ENNReal.ofReal_ne_top)) (hMp.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hIAc.add_measure (hIA.smul_measure ENNReal.ofReal_ne_top))
      (hMm.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure hIAc (hIA.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_map (pert_measurable_shiftT (-ε)).aemeasurable hg.aestronglyMeasurable,
    integral_map (pert_measurable_shiftT ε).aemeasurable hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hab1, ENNReal.toReal_ofReal h.ha, ENNReal.toReal_ofReal h.hb,
    ← integral_add_compl h.hA hI]
  have hR : ∫ p in A, (a * g (shiftT (-ε) p) + b * g (shiftT ε p) - (a + b) * g p) ∂f =
      a * ∫ p in A, g (shiftT (-ε) p) ∂f + b * ∫ p in A, g (shiftT ε p) ∂f -
        (a + b) * ∫ p in A, g p ∂f := by
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
    · exact hIm.const_mul a
    · exact hIp.const_mul b
    · exact (hIm.const_mul a).add (hIp.const_mul b)
    · exact hIA.const_mul (a + b)
  rw [hR]
  simp only [smul_eq_mul]
  ring

lemma integral_V_perturb (hM : M.Standing) (h : PertOK M f A a b ε) :
    ∫ p, M.V p.1 p.2 ∂(perturb f A a b ε) = ∫ p, M.V p.1 p.2 ∂f +
      ∫ p in A, (a * M.V p.1 (p.2 - ε) + b * M.V p.1 (p.2 + ε) - (a + b) * M.V p.1 p.2) ∂f := by
  have := integral_perturb M f A a b ε hM h (fun p => M.V p.1 p.2) hM.V_meas hM.V_bdd
  rw [this]
  simp only [shiftT, sub_eq_add_neg]

lemma perturb_inDelta (hM : M.Standing) (h : PertOK M f A a b ε) :
    M.InDeltaMu0 (perturb f A a b ε) := by
  haveI := h.hf.1
  have hab1 : 0 ≤ 1 - a - b := by linarith [h.hab]
  refine ⟨⟨?_⟩, ?_, fun θ => ?_⟩
  · unfold perturb
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply (pert_measurable_shiftT _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [add_assoc, add_assoc, ← add_mul, ← add_mul, ← ENNReal.ofReal_add h.ha h.hb,
      ← ENNReal.ofReal_add hab1 (by linarith [h.ha, h.hb]),
      show 1 - a - b + (a + b) = 1 by ring, ENNReal.ofReal_one, one_mul]
    rw [add_comm, measure_add_measure_compl h.hA, measure_univ]
  · have hDm := pert_measurableSet_D M
    have h1 : (f.restrict Aᶜ) M.Dᶜ = 0 := by
      rw [Measure.restrict_apply hDm.compl]; exact measure_mono_null inter_subset_left h.hf.2.1
    have h2 : (f.restrict A) M.Dᶜ = 0 := by
      rw [Measure.restrict_apply hDm.compl,
        Set.eq_empty_of_forall_notMem (s := M.Dᶜ ∩ A) (fun p hp => hp.1 (h.hAD hp.2)), measure_empty]
    have h3 : ∀ c, (c = ε ∨ c = -ε) → ((f.restrict A).map (shiftT c)) M.Dᶜ = 0 := by
      intro c hc
      rw [Measure.map_apply (pert_measurable_shiftT c) hDm.compl,
        Measure.restrict_apply ((pert_measurable_shiftT c) hDm.compl)]
      rw [Set.eq_empty_of_forall_notMem (s := shiftT c ⁻¹' M.Dᶜ ∩ A) (fun p hp => ?_), measure_empty]
      have := pert_shift_mem h hp.2
      rcases hc with rfl | rfl
      · exact hp.1 this.2
      · exact hp.1 this.1
    unfold perturb
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, h1, h2,
      h3 ε (Or.inl rfl), h3 (-ε) (Or.inr rfl), smul_zero, add_zero]
  · have hmeas : Measurable (fun p : (Θ → ℝ) × ℝ => p.1 θ) :=
      (measurable_pi_apply θ).comp measurable_fst
    have hbd : ∃ C, ∀ p ∈ M.D, |(fun p : (Θ → ℝ) × ℝ => p.1 θ) p| ≤ C := by
      refine ⟨1, fun p hp => ?_⟩
      have h0 : 0 ≤ p.1 θ := hp.1.1 θ
      have h1 : p.1 θ ≤ 1 := by
        rw [← hp.1.2]
        exact Finset.single_le_sum (fun i _ => hp.1.1 i) (Finset.mem_univ θ)
      simp only [abs_le]; constructor <;> linarith
    rw [integral_perturb M f A a b ε hM h _ hmeas hbd]
    simp only [shiftT]
    have hz : ∀ p : (Θ → ℝ) × ℝ, a * p.1 θ + b * p.1 θ - (a + b) * p.1 θ = 0 := fun p => by ring
    simp only [hz, integral_zero, add_zero]
    exact h.hf.2.2 θ

lemma pert_setIntegral (hM : M.Standing) (h : PertOK M f A a b ε) (t : ℝ)
    (φ : (Θ → ℝ) × ℝ → ℝ) (hφ : Measurable φ) (hφb : ∃ C, ∀ p ∈ M.D, |φ p| ≤ C) :
    ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, φ p ∂(perturb f A a b ε) =
      ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, φ p ∂f +
      ∫ p in A, (a * (if t < p.2 - ε then φ (p.1, p.2 - ε) else 0) +
        b * (if t < p.2 + ε then φ (p.1, p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then φ p else 0)) ∂f := by
  have hS : MeasurableSet {p : (Θ → ℝ) × ℝ | t < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  obtain ⟨C, hC⟩ := hφb
  have hgb : ∃ C, ∀ p ∈ M.D, |({p : (Θ → ℝ) × ℝ | t < p.2}.indicator φ) p| ≤ C := by
    refine ⟨max C 0, fun p hp => ?_⟩
    rw [Set.indicator_apply]
    split_ifs
    · exact (hC p hp).trans (le_max_left _ _)
    · simp
  rw [← integral_indicator hS, ← integral_indicator hS,
    integral_perturb M f A a b ε hM h _ (hφ.indicator hS) hgb]
  congr 1

lemma contValue_perturb (hM : M.Standing) (h : PertOK M f A a b ε) (t : ℝ) :
    M.contValue (perturb f A a b ε) t = M.contValue f t +
      ∫ p in A, (a * (if t < p.2 - ε then M.U p.1 (p.2 - ε) else 0) +
        b * (if t < p.2 + ε then M.U p.1 (p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then M.U p.1 p.2 else 0)) ∂f := by
  exact pert_setIntegral M f A a b ε hM h t (fun p => M.U p.1 p.2) hM.U_meas hM.U_bdd

lemma contBelief_perturb (hM : M.Standing) (h : PertOK M f A a b ε) (t : ℝ) (θ : Θ) :
    contBelief (perturb f A a b ε) t θ = contBelief f t θ +
      ∫ p in A, (a * (if t < p.2 - ε then p.1 θ else 0) +
        b * (if t < p.2 + ε then p.1 θ else 0) -
        (a + b) * (if t < p.2 then p.1 θ else 0)) ∂f := by
  have hmeas : Measurable (fun p : (Θ → ℝ) × ℝ => p.1 θ) :=
    (measurable_pi_apply θ).comp measurable_fst
  have hbd : ∃ C, ∀ p ∈ M.D, |(fun p : (Θ → ℝ) × ℝ => p.1 θ) p| ≤ C := by
    refine ⟨1, fun p hp => ?_⟩
    have h0 : 0 ≤ p.1 θ := hp.1.1 θ
    have h1 : p.1 θ ≤ 1 := by
      rw [← hp.1.2]
      exact Finset.single_le_sum (fun i _ => hp.1.1 i) (Finset.mem_univ θ)
    simp only [abs_le]; constructor <;> linarith
  exact pert_setIntegral M f A a b ε hM h t (fun p => p.1 θ) hmeas hbd

end PERT

end PersuasionStopping.T3


open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T4
variable {Θ : Type} [Fintype Θ]

/-- `(μ, τ) ↦ (μ, a)`. -/
def setTime (a : ℝ) (p : (Θ → ℝ) × ℝ) : (Θ → ℝ) × ℝ := (p.1, a)

/-- Late truncation: a fraction `ρ` of the mass of `g` stopping after `a` stops at `a` instead
(same beliefs). -/
noncomputable def truncate (g : Measure ((Θ → ℝ) × ℝ)) (a ρ : ℝ) : Measure ((Θ → ℝ) × ℝ) :=
  g.restrict {p | p.2 ≤ a} + ENNReal.ofReal (1 - ρ) • g.restrict {p | a < p.2} +
    ENNReal.ofReal ρ • (g.restrict {p | a < p.2}).map (setTime a)

end PersuasionStopping.T4


open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T4
open Model PersuasionStopping.T3
variable {Θ : Type} [Fintype Θ]

/-! ## EReal bookkeeping -/

lemma t4c_inf_le_sup (M : Model Θ) (hM : M.Standing) (W1 : (Θ → ℝ) → ℝ → ℝ) (t : ℝ) :
    Model.Jinf W1 t ≤ Model.Jsup W1 t := by
  unfold Model.Jinf Model.Jsup
  exact (iInf₂_le M.μ0 hM.prior_mem).trans (le_iSup₂ (f := fun μ (_ : μ ∈ stdSimplex ℝ Θ) =>
    ((W1 μ t : ℝ) : EReal)) M.μ0 hM.prior_mem)

lemma t4c_bdd (M : Model Θ) (W1 : (Θ → ℝ) → ℝ → ℝ) (y : EReal) :
    BddAbove {s ∈ M.T | y ≤ Model.Jsup W1 s} := ⟨M.Tbar, fun s hs => hs.1.2⟩

lemma le_jsupInv (M : Model Θ) (hM : M.Standing) (W1 : (Θ → ℝ) → ℝ → ℝ) (tl : ℝ)
    (htl : tl ∈ M.T) : tl ≤ M.JsupInv W1 (Model.Jinf W1 tl) :=
  le_csSup (t4c_bdd M W1 _) ⟨htl, t4c_inf_le_sup M hM W1 tl⟩

lemma t4c_one (M : Model Θ) (hM : M.Standing) (W1 : (Θ → ℝ) → ℝ → ℝ) (tl a : ℝ)
    (htl : tl ∈ M.T) (haT : a ∈ M.T) (ha : M.JsupInv W1 (Model.Jinf W1 tl) < a) :
    tl < a ∧ ∃ J y : ℝ, J < y ∧ ∀ μ ∈ stdSimplex ℝ Θ, W1 μ a ≤ J ∧ y ≤ W1 μ tl := by
  refine ⟨(le_jsupInv M hM W1 tl htl).trans_lt ha, ?_⟩
  set y := Model.Jinf W1 tl with hy
  set J := Model.Jsup W1 a with hJ
  have hlt : J < y := by
    by_contra h
    push Not at h
    have : a ≤ M.JsupInv W1 y := le_csSup (t4c_bdd M W1 _) ⟨haT, h⟩
    exact absurd ha (not_lt.2 this)
  have hJlo : ∀ μ ∈ stdSimplex ℝ Θ, ((W1 μ a : ℝ) : EReal) ≤ J := fun μ hμ =>
    le_iSup₂ (f := fun μ (_ : μ ∈ stdSimplex ℝ Θ) => ((W1 μ a : ℝ) : EReal)) μ hμ
  have hyhi : ∀ μ ∈ stdSimplex ℝ Θ, y ≤ ((W1 μ tl : ℝ) : EReal) := fun μ hμ => iInf₂_le μ hμ
  have hJbot : J ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hJlo _ hM.prior_mem)
  have hJtop : J ≠ ⊤ := ne_top_of_lt hlt
  have hytop : y ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) (hyhi _ hM.prior_mem)
  have hybot : y ≠ ⊥ := ne_bot_of_gt hlt
  have eJ : J = ((J.toReal : ℝ) : EReal) := (EReal.coe_toReal hJtop hJbot).symm
  have ey : y = ((y.toReal : ℝ) : EReal) := (EReal.coe_toReal hytop hybot).symm
  refine ⟨J.toReal, y.toReal, ?_, fun μ hμ => ⟨?_, ?_⟩⟩
  · have := hlt; rw [eJ, ey] at this; exact EReal.coe_lt_coe_iff.1 this
  · have := hJlo μ hμ; rw [eJ] at this; exact EReal.coe_le_coe_iff.1 this
  · have := hyhi μ hμ; rw [ey] at this; exact EReal.coe_le_coe_iff.1 this

/-- EReal bookkeeping for the bound of Theorem 4 (NOTES_R4 Step 0c). -/
lemma jbound (M : Model Θ) (hM : M.Standing) (V1 U1 : (Θ → ℝ) → ℝ → ℝ) (tl a : ℝ)
    (htl : tl ∈ M.T) (haT : a ∈ M.T)
    (ha : max (M.JsupInv V1 (Model.Jinf V1 tl)) (M.JsupInv U1 (Model.Jinf U1 tl)) < a) :
    tl < a ∧ ∃ JV yV JU yU : ℝ, JV < yV ∧ JU < yU ∧
      ∀ μ ∈ stdSimplex ℝ Θ, V1 μ a ≤ JV ∧ yV ≤ V1 μ tl ∧ U1 μ a ≤ JU ∧ yU ≤ U1 μ tl := by
  obtain ⟨htla, JV, yV, h1, hV⟩ := t4c_one M hM V1 tl a htl haT ((le_max_left _ _).trans_lt ha)
  obtain ⟨-, JU, yU, h2, hU⟩ := t4c_one M hM U1 tl a htl haT ((le_max_right _ _).trans_lt ha)
  exact ⟨htla, JV, yV, JU, yU, h1, h2, fun μ hμ =>
    ⟨(hV μ hμ).1, (hV μ hμ).2, (hU μ hμ).1, (hU μ hμ).2⟩⟩


/-! ## Support facts -/

lemma t4c_support_compact (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) :
    IsCompact f.support := by
  have hD : IsCompact M.D := (isCompact_stdSimplex ℝ Θ).prod isCompact_Icc
  exact hD.of_isClosed_subset Measure.isClosed_support fun p hp =>
    reg_support_mem_D M f hf ((reg_inSupport_iff f p).2 hp)

lemma t4c_S_eq (f : Measure ((Θ → ℝ) × ℝ)) :
    {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)} = Prod.snd '' f.support := by
  ext t; constructor
  · rintro ⟨μ, hμ⟩; exact ⟨(μ, t), (reg_inSupport_iff f _).1 hμ, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, (reg_inSupport_iff f _).2 hp⟩

lemma t4c_S_ne (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) :
    (f.support).Nonempty := by
  have := hf.1
  by_contra hS
  rw [Set.not_nonempty_iff_eq_empty] at hS
  have h0 := Measure.measure_compl_support (μ := f)
  rw [hS, compl_empty, measure_univ] at h0
  exact one_ne_zero h0

/-- Support facts at `t̲` (NOTES_R4 Step 0a). -/
lemma infTime_props (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) :
    Model.infTime f ∈ M.T ∧ Model.infTime f ≤ Model.supTime f ∧
      (∃ μ' ∈ stdSimplex ℝ Θ, InSupport f (μ', Model.infTime f)) ∧
      f {p | p.2 < Model.infTime f} = 0 := by
  set S := {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)} with hSdef
  have hSc : IsCompact S := by
    rw [hSdef, t4c_S_eq]; exact (t4c_support_compact M f hf).image continuous_snd
  have hSne : S.Nonempty := by
    rw [hSdef, t4c_S_eq]; exact (t4c_S_ne M f hf).image _
  have hmem : sInf S ∈ S := hSc.sInf_mem hSne
  have hST : S ⊆ M.T := by
    rintro t ⟨μ, hμ⟩; exact (reg_support_mem_D M f hf hμ).2
  have hbdd : BddAbove S := ⟨M.Tbar, fun t ht => (hST ht).2⟩
  obtain ⟨μ', hμ'⟩ := hmem
  refine ⟨hST ⟨μ', hμ'⟩, ?_, ⟨μ', (reg_support_mem_D M f hf hμ').1, hμ'⟩, ?_⟩
  · exact (csInf_le hSc.bddBelow ⟨μ', hμ'⟩).trans (le_csSup hbdd ⟨μ', hμ'⟩)
  · refine measure_mono_null (fun p hp => ?_) (Measure.measure_compl_support (μ := f))
    intro hsup
    have : p.2 ∈ S := ⟨p.1, (reg_inSupport_iff f _).2 hsup⟩
    exact absurd (csInf_le hSc.bddBelow this) (not_le.2 hp)

/-- Positive mass after any time before `t̄` (NOTES_R4 Step 0d). -/
lemma tail_pos (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (a : ℝ) (ha : a < Model.supTime f) : 0 < f {p | a < p.2} := by
  set S := {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)} with hSdef
  have hSne : S.Nonempty := by
    rw [hSdef, t4c_S_eq]; exact (t4c_S_ne M f hf).image _
  obtain ⟨s, ⟨μ, hμ⟩, has⟩ := exists_lt_of_lt_csSup hSne ha
  exact hμ _ ((isOpen_lt continuous_const continuous_snd).mem_nhds has)

/-! ## Time calculus -/

/-- Time calculus for a twice differentiable strictly concave function on `T` (NOTES_R4 Step 1). -/
lemma concave_calc (M : Model Θ) (hM : M.Standing) (W W1 W2 : ℝ → ℝ)
    (hW : ∀ t ∈ M.T, HasDerivWithinAt W (W1 t) M.T t ∧ HasDerivWithinAt W1 (W2 t) M.T t)
    (hneg : ∀ t ∈ M.T, W2 t < 0) :
    ContinuousOn W1 M.T ∧ StrictAntiOn W1 M.T ∧
      (∀ a ∈ M.T, ∀ τ ∈ M.T, W τ ≤ W a + (τ - a) * W1 a) ∧
      (∀ t ∈ M.T, ∀ t' ∈ M.T, t ≤ t' → (t' - t) * W1 t' ≤ W t' - W t) := by
  have hT : M.T = Icc 0 M.Tbar := rfl
  have hint : interior M.T = Ioo 0 M.Tbar := by rw [hT, interior_Icc]
  have hcW : ContinuousOn W M.T := fun t ht => (hW t ht).1.continuousWithinAt
  have hcW1 : ContinuousOn W1 M.T := fun t ht => (hW t ht).2.continuousWithinAt
  have hnhds : ∀ x ∈ Ioo 0 M.Tbar, M.T ∈ 𝓝 x := fun x hx => Icc_mem_nhds hx.1 hx.2
  have hanti : StrictAntiOn W1 M.T := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 M.Tbar) hcW1 (fun x hx => ?_)
      (fun x hx => hneg x (interior_subset hx))
    simp only [Model.T, interior_Icc] at hx ⊢
    exact ((hW x (Ioo_subset_Icc_self hx)).2.hasDerivAt (hnhds x hx)).hasDerivWithinAt
  -- MVT on [u, v] ⊆ T
  have mvt : ∀ u ∈ M.T, ∀ v ∈ M.T, u < v → ∃ c ∈ Ioo u v, W v - W u = W1 c * (v - u) := by
    intro u hu v hv huv
    obtain ⟨c, hc, hcv⟩ := exists_hasDerivAt_eq_slope W W1 huv
      (hcW.mono (Icc_subset_Icc hu.1 hv.2)) (fun x hx => (hW x
        ⟨hu.1.trans hx.1.le, hx.2.le.trans hv.2⟩).1.hasDerivAt
          (hnhds x ⟨hu.1.trans_lt hx.1, hx.2.trans_le hv.2⟩))
    refine ⟨c, hc, ?_⟩
    rw [hcv]; field_simp [(sub_pos.2 huv).ne']
  have hcT : ∀ u ∈ M.T, ∀ v ∈ M.T, ∀ c ∈ Ioo u v, c ∈ M.T := fun u hu v hv c hc =>
    ⟨hu.1.trans hc.1.le, hc.2.le.trans hv.2⟩
  refine ⟨hcW1, hanti, fun a ha τ hτ => ?_, fun t ht t' ht' htt' => ?_⟩
  · rcases lt_trichotomy a τ with h | h | h
    · obtain ⟨c, hc, he⟩ := mvt a ha τ hτ h
      have : W1 c < W1 a := hanti ha (hcT a ha τ hτ c hc) hc.1
      nlinarith [sub_pos.2 h]
    · subst h; simp
    · obtain ⟨c, hc, he⟩ := mvt τ hτ a ha h
      have : W1 a < W1 c := hanti (hcT τ hτ a ha c hc) ha hc.2
      nlinarith [sub_pos.2 h]
  · rcases eq_or_lt_of_le htt' with h | h
    · subst h; simp
    · obtain ⟨c, hc, he⟩ := mvt t ht t' ht' h
      have : W1 t' < W1 c := hanti (hcT t ht t' ht' c hc) ht' hc.2
      nlinarith [sub_pos.2 h]

/-! ## Truncation -/

lemma t4c_meas_setTime (a : ℝ) : Measurable (setTime (Θ := Θ) a) :=
  measurable_fst.prodMk measurable_const

lemma t4c_mle (a : ℝ) : MeasurableSet {p : (Θ → ℝ) × ℝ | p.2 ≤ a} :=
  measurableSet_le measurable_snd measurable_const

lemma t4c_mlt (a : ℝ) : MeasurableSet {p : (Θ → ℝ) × ℝ | a < p.2} :=
  measurableSet_lt measurable_const measurable_snd

lemma truncate_isFinite (g : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure g] (a ρ : ℝ) :
    IsFiniteMeasure (truncate g a ρ) := by
  haveI := Measure.isFiniteMeasure_map (g.restrict {p : (Θ → ℝ) × ℝ | a < p.2}) (setTime a)
  unfold truncate
  refine ⟨?_⟩
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨measure_lt_top _ _,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

lemma truncate_univ (g : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure g] (a ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : truncate g a ρ Set.univ = g Set.univ := by
  unfold truncate
  simp only [Measure.add_apply, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, Measure.map_apply (t4c_meas_setTime a) MeasurableSet.univ, preimage_univ,
    smul_eq_mul]
  have hsplit : g univ = g {p : (Θ → ℝ) × ℝ | p.2 ≤ a} + g {p : (Θ → ℝ) × ℝ | a < p.2} := by
    rw [← measure_union _ (t4c_mlt a)]
    · congr 1; ext p; simp [le_or_gt]
    · exact disjoint_left.2 fun p (h1 : p.2 ≤ a) (h2 : a < p.2) => absurd h1 (not_le.2 h2)
  rw [hsplit, add_assoc, ← add_mul, ← ENNReal.ofReal_add (by linarith) hρ0]
  simp

/-- Integral formula for the late truncation (NOTES_R4 Step 3 / L4). -/
lemma integral_truncate (g : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure g] (a ρ : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (h : (Θ → ℝ) × ℝ → ℝ) (hm : Measurable h)
    (hi : Integrable h g) (hi' : Integrable (fun p => h (setTime a p)) (g.restrict {p | a < p.2})) :
    ∫ p, h p ∂(truncate g a ρ) =
      ∫ p, h p ∂g + ρ * ∫ p in {p | a < p.2}, (h (setTime a p) - h p) ∂g := by
  have hmap : Integrable h ((g.restrict {p | a < p.2}).map (setTime a)) :=
    (integrable_map_measure hm.aestronglyMeasurable (t4c_meas_setTime a).aemeasurable).2 hi'
  haveI := Measure.isFiniteMeasure_map (g.restrict {p : (Θ → ℝ) × ℝ | a < p.2}) (setTime a)
  unfold truncate
  rw [integral_add_measure (hi.restrict.add_measure (hi.restrict.smul_measure ENNReal.ofReal_ne_top))
      (hmap.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure hi.restrict (hi.restrict.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_map (t4c_meas_setTime a).aemeasurable hm.aestronglyMeasurable,
    integral_sub hi' hi.restrict,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hρ0]
  have hsplit : ∫ p, h p ∂g = ∫ p in {p | p.2 ≤ a}, h p ∂g + ∫ p in {p | a < p.2}, h p ∂g := by
    have hU : {p : (Θ → ℝ) × ℝ | p.2 ≤ a} ∪ {p | a < p.2} = univ := by
      ext p; simp [le_or_gt]
    rw [← setIntegral_union _ (t4c_mlt a) hi.integrableOn hi.integrableOn, hU, setIntegral_univ]
    exact disjoint_left.2 fun p (h1 : p.2 ≤ a) (h2 : a < p.2) => absurd h1 (not_le.2 h2)
  rw [hsplit]; simp only [smul_eq_mul]; ring

end PersuasionStopping.T4

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T4
open Model PersuasionStopping.T3
variable {Θ : Type} [Fintype Θ]

/-- Move the atom at time `tl` to time `tl + s`. -/
noncomputable def t4a_g0 (f : Measure ((Θ → ℝ) × ℝ)) (tl s : ℝ) : Measure ((Θ → ℝ) × ℝ) :=
  f.restrict {p | p.2 = tl}ᶜ + (f.restrict {p | p.2 = tl}).map (shiftT s)

lemma t4a_measE (tl : ℝ) : MeasurableSet {p : (Θ → ℝ) × ℝ | p.2 = tl} :=
  measurableSet_eq_fun measurable_snd measurable_const

lemma t4a_measA (a : ℝ) : MeasurableSet {p : (Θ → ℝ) × ℝ | a < p.2} :=
  measurableSet_lt measurable_const measurable_snd

lemma t4a_meas_shift (c : ℝ) : Measurable (shiftT (Θ := Θ) c) :=
  measurable_fst.prodMk (measurable_snd.add_const c)

lemma t4a_meas_setTime (a : ℝ) : Measurable (setTime (Θ := Θ) a) :=
  measurable_fst.prodMk measurable_const

instance t4a_g0_finite (f : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure f] (tl s : ℝ) :
    IsFiniteMeasure (t4a_g0 f tl s) := by
  unfold t4a_g0; infer_instance

lemma t4a_g0_restrict_A (f : Measure ((Θ → ℝ) × ℝ)) (tl s a : ℝ) (h : tl + s ≤ a)
    (hs : 0 ≤ s) :
    (t4a_g0 f tl s).restrict {p | a < p.2} = f.restrict {p | a < p.2} := by
  unfold t4a_g0
  rw [Measure.restrict_add, Measure.restrict_map (t4a_meas_shift s) (t4a_measA a),
    Measure.restrict_restrict (t4a_measA a), Measure.restrict_restrict
      ((t4a_measA a).preimage (t4a_meas_shift s))]
  have h1 : {p : (Θ → ℝ) × ℝ | a < p.2} ∩ {p | p.2 = tl}ᶜ = {p | a < p.2} := by
    ext p; simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff]
    constructor
    · exact fun h => h.1
    · intro hp; exact ⟨hp, fun he => by linarith⟩
  have h2 : (shiftT s ⁻¹' {p : (Θ → ℝ) × ℝ | a < p.2}) ∩ {p | p.2 = tl} = ∅ := by
    ext p; simp only [mem_inter_iff, mem_preimage, mem_setOf_eq, shiftT, mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2; linarith
  rw [h1, h2]; simp

/-- Integral formula for the combined modification (atom moved by `s`, tail truncated). -/
lemma t4a_formula (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (tl a s ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) (hta : tl + s ≤ a)
    (hTs : tl + s ≤ M.Tbar) (haT : a ∈ M.T)
    (h : (Θ → ℝ) × ℝ → ℝ) (hm : Measurable h) (hb : ∃ C, ∀ p ∈ M.D, |h p| ≤ C) :
    ∫ p, h p ∂(truncate (t4a_g0 f tl s) a ρ) = ∫ p, h p ∂f +
      ∫ p in {p | p.2 = tl}, (h (shiftT s p) - h p) ∂f +
      ρ * ∫ p in {p | a < p.2}, (h (setTime a p) - h p) ∂f := by
  have := hf.1
  obtain ⟨C, hC⟩ := hb
  have hD := reg_ae_D M f hf
  have hI : Integrable h f := reg_integrable_bdd M f hf h hm C
    (by filter_upwards [hD] with p hp using hC p hp)
  have hIs : Integrable (h ∘ shiftT s) (f.restrict {p | p.2 = tl}) := by
    refine Integrable.of_bound (hm.comp (t4a_meas_shift s)).aestronglyMeasurable C ?_
    rw [ae_restrict_iff' (t4a_measE tl)]
    filter_upwards [hD] with p hp hpE
    have : shiftT s p ∈ M.D := by
      have hpE' : p.2 = tl := hpE
      refine ⟨hp.1, ?_, ?_⟩ <;> simp only [shiftT] <;> linarith [hp.2.1]
    simpa [Real.norm_eq_abs] using hC _ this
  have hIt : Integrable (fun p => h (setTime a p)) (f.restrict {p | a < p.2}) := by
    refine Integrable.of_bound (hm.comp (t4a_meas_setTime a)).aestronglyMeasurable C ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hD] with p hp
    have : setTime a p ∈ M.D := ⟨hp.1, haT⟩
    simpa [Real.norm_eq_abs] using hC _ this
  have hMap : Integrable h ((f.restrict {p | p.2 = tl}).map (shiftT s)) :=
    (integrable_map_measure hm.aestronglyMeasurable
      (t4a_meas_shift s).aemeasurable).2 hIs
  have hIg0 : Integrable h (t4a_g0 f tl s) := hI.restrict.add_measure hMap
  rw [integral_truncate (t4a_g0 f tl s) a ρ hρ0 hρ1 h hm hIg0
    (by rw [t4a_g0_restrict_A f tl s a hta hs]; exact hIt),
    t4a_g0_restrict_A f tl s a hta hs]
  congr 1
  unfold t4a_g0
  rw [integral_add_measure hI.restrict hMap,
    integral_map (t4a_meas_shift s).aemeasurable hm.aestronglyMeasurable,
    ← integral_add_compl (t4a_measE tl) hI]
  have := integral_sub hIs hI.restrict
  simp only [Function.comp_def] at this
  rw [this]
  ring

lemma t4a_cv (M : Model Θ) (ν : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) :
    M.contValue ν t = ∫ p, (if t < p.2 then M.U p.1 p.2 else 0) ∂ν := by
  unfold contValue
  rw [← integral_indicator (t4a_measA t)]
  congr 1

lemma t4a_cb (ν : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) (θ : Θ) :
    contBelief ν t θ = ∫ p, (if t < p.2 then p.1 θ else 0) ∂ν := by
  unfold contBelief
  rw [← integral_indicator (t4a_measA t)]
  congr 1

/-- Difference quotients at `tl` along an atom: for small `s > 0`,
`∫_E (W(μ, tl+s) − W(μ, tl)) ≥ s · c · f(E)` whenever `c < y ≤ W1(·, tl)`. -/
lemma t4a_dq (M : Model Θ) (hM : M.Standing) (W W1 W2 : (Θ → ℝ) → ℝ → ℝ)
    (hW : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (W μ) (W1 μ t) M.T t ∧ HasDerivWithinAt (W1 μ) (W2 μ t) M.T t)
    (hneg : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, W2 μ t < 0)
    (hWm : Measurable (Function.uncurry W)) (hWb : ∃ C, ∀ p ∈ M.D, |W p.1 p.2| ≤ C)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (tl : ℝ) (htl : tl ∈ M.T)
    (htlT : tl < M.Tbar) (c y : ℝ) (hcy : c < y) (hy : ∀ μ ∈ stdSimplex ℝ Θ, y ≤ W1 μ tl) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), s * (c * f.real {p | p.2 = tl}) ≤
      ∫ p in {p | p.2 = tl}, (W p.1 (tl + s) - W p.1 tl) ∂f := by
  have := hf.1
  set E : Set ((Θ → ℝ) × ℝ) := {p | p.2 = tl} with hE
  set α := f.real E with hα
  by_cases hα0 : α = 0
  · have hE0 : f E = 0 := by
      rw [hα, measureReal_eq_zero_iff] at hα0; exact hα0
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Measure.restrict_eq_zero.2 hE0, hα0]; simp
  have hαpos : 0 < α := lt_of_le_of_ne measureReal_nonneg (Ne.symm hα0)
  obtain ⟨C, hC⟩ := hWb
  set c' := (c + y) / 2 with hc'
  set t1 := (tl + M.Tbar) / 2 with ht1
  have htl0 : 0 ≤ tl := htl.1
  have ht1T : t1 ∈ M.T := ⟨by linarith, by linarith⟩
  have hTT : M.Tbar ∈ M.T := ⟨by linarith, le_rfl⟩
  set B0 := 2 * C / (M.Tbar - t1) with hB0
  -- difference quotient
  let Dq : ℝ → (Θ → ℝ) → ℝ := fun s μ => (W μ (tl + s) - W μ tl) / s
  let φ : ℝ → (Θ → ℝ) × ℝ → ℝ := fun s p => min (Dq s p.1 - c') 0
  have hmeasW : ∀ r : ℝ, Measurable (fun p : (Θ → ℝ) × ℝ => W p.1 r) := fun r =>
    hWm.comp (measurable_fst.prodMk measurable_const)
  have hmeasDq : ∀ s, Measurable (fun p : (Θ → ℝ) × ℝ => Dq s p.1) := fun s =>
    ((hmeasW (tl + s)).sub (hmeasW tl)).div_const s
  -- pointwise lower bound
  have hlow : ∀ μ ∈ stdSimplex ℝ Θ, ∀ s, 0 < s → s ≤ t1 - tl → -B0 ≤ Dq s μ := by
    intro μ hμ s hs hs1
    obtain ⟨-, hanti, htan, hsec⟩ := concave_calc M hM (W μ) (W1 μ) (W2 μ) (hW μ hμ) (hneg μ hμ)
    have hts : tl + s ∈ M.T := ⟨by linarith, by linarith⟩
    have h1 := hsec tl htl (tl + s) hts (by linarith)
    have h2 : W1 μ t1 ≤ W1 μ (tl + s) := hanti.antitoneOn hts ht1T (by linarith)
    have h3 := htan t1 ht1T M.Tbar hTT
    have hC1 := hC (μ, M.Tbar) ⟨hμ, hTT⟩
    have hC2 := hC (μ, t1) ⟨hμ, ht1T⟩
    simp only at hC1 hC2
    have hpos : 0 < M.Tbar - t1 := by linarith
    have h4 : -B0 ≤ W1 μ t1 := by
      rw [hB0, neg_le, le_div_iff₀ hpos]
      have := abs_le.1 hC1; have := abs_le.1 hC2
      nlinarith
    have h5 : W1 μ (tl + s) ≤ Dq s μ := by
      show W1 μ (tl + s) ≤ (W μ (tl + s) - W μ tl) / s
      rw [le_div_iff₀ hs]; simp only [add_sub_cancel_left] at h1; linarith
    linarith
  -- pointwise limit
  have hlim : ∀ μ ∈ stdSimplex ℝ Θ, Tendsto (fun s => Dq s μ) (𝓝[>] 0) (𝓝 (W1 μ tl)) := by
    intro μ hμ
    have hd := (hasDerivWithinAt_iff_tendsto_slope.1 (hW μ hμ tl htl).1)
    have hg : Tendsto (fun s : ℝ => tl + s) (𝓝[>] 0) (𝓝[M.T \ {tl}] tl) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => tl + s) (𝓝 0) (𝓝 (tl + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rw [add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      · have hI : Set.Ioo (0:ℝ) (M.Tbar - tl) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by linarith)
        filter_upwards [hI] with s hs
        refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
        simp only [mem_singleton_iff]; linarith [hs.1]
    refine (hd.comp hg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [Function.comp, Dq, slope_def_field, add_sub_cancel_left]
  have hφlim : ∀ μ ∈ stdSimplex ℝ Θ, Tendsto (fun s => min (Dq s μ - c') 0) (𝓝[>] 0) (𝓝 0) := by
    intro μ hμ
    have h := ((hlim μ hμ).sub_const c').min (tendsto_const_nhds (x := (0:ℝ)))
    have hpos : 0 ≤ W1 μ tl - c' := by have := hy μ hμ; rw [hc']; linarith
    rwa [min_eq_right hpos] at h
  -- dominated convergence
  have hDCT : Tendsto (fun s => ∫ p in E, φ s p ∂f) (𝓝[>] 0) (𝓝 (∫ p in E, (0:ℝ) ∂f)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => |B0| + |c'|) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun s =>
        (((hmeasDq s).sub_const c').min measurable_const).aestronglyMeasurable
    · have hI : Set.Ioc (0:ℝ) (t1 - tl) ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT (by linarith)
      filter_upwards [hI] with s hs
      refine ae_restrict_of_ae ?_
      filter_upwards [reg_ae_simplex M f hf] with p hp
      have h1 := hlow p.1 hp s hs.1 hs.2
      simp only [φ, Real.norm_eq_abs]
      rw [abs_le]; constructor
      · have : min (Dq s p.1 - c') 0 ≥ min (-B0 - c') 0 := min_le_min (by linarith) le_rfl
        have : min (-B0 - c') 0 ≥ -(|B0| + |c'|) := le_min (by
          linarith [le_abs_self B0, le_abs_self c']) (by linarith [abs_nonneg B0, abs_nonneg c'])
        linarith
      · linarith [min_le_right (Dq s p.1 - c') 0, abs_nonneg B0, abs_nonneg c']
    · exact integrable_const _
    · refine ae_restrict_of_ae ?_
      filter_upwards [reg_ae_simplex M f hf] with p hp using hφlim p.1 hp
  simp only [integral_zero] at hDCT
  have hgap : 0 < (c' - c) * α := mul_pos (by rw [hc']; linarith) hαpos
  have hev := hDCT.eventually (lt_mem_nhds (show -((c' - c) * α) < 0 by linarith))
  have hI : Set.Ioc (0:ℝ) (t1 - tl) ∈ 𝓝[>] (0:ℝ) := Ioc_mem_nhdsGT (by linarith)
  filter_upwards [hev, hI] with s hs hsI
  have hs0 : 0 < s := hsI.1
  -- integrability on E
  have hDqI : Integrable (fun p : (Θ → ℝ) × ℝ => Dq s p.1) (f.restrict E) := by
    refine Integrable.of_bound (hmeasDq s).aestronglyMeasurable (2 * |C| / s) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [reg_ae_D M f hf] with p hp
    rw [Real.norm_eq_abs]
    show |(W p.1 (tl + s) - W p.1 tl) / s| ≤ 2 * |C| / s
    rw [abs_div, abs_of_pos hs0]
    gcongr
    have hts : tl + s ∈ M.T := ⟨by linarith, by linarith [hsI.2]⟩
    have h1 := hC (p.1, tl + s) ⟨hp.1, hts⟩
    have h2 := hC (p.1, tl) ⟨hp.1, htl⟩
    simp only at h1 h2
    calc |W p.1 (tl + s) - W p.1 tl| ≤ |W p.1 (tl + s)| + |W p.1 tl| := abs_sub _ _
      _ ≤ |C| + |C| := add_le_add (h1.trans (le_abs_self C)) (h2.trans (le_abs_self C))
      _ = 2 * |C| := by ring
  have hφI : Integrable (φ s) (f.restrict E) := by
    refine Integrable.of_bound (((hmeasDq s).sub_const c').min measurable_const).aestronglyMeasurable
      (|B0| + |c'|) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [reg_ae_simplex M f hf] with p hp
    have h1 := hlow p.1 hp s hsI.1 hsI.2
    simp only [φ, Real.norm_eq_abs]
    rw [abs_le]; constructor
    · have : min (Dq s p.1 - c') 0 ≥ min (-B0 - c') 0 := min_le_min (by linarith) le_rfl
      have : min (-B0 - c') 0 ≥ -(|B0| + |c'|) := le_min (by
        linarith [le_abs_self B0, le_abs_self c']) (by linarith [abs_nonneg B0, abs_nonneg c'])
      linarith
    · linarith [min_le_right (Dq s p.1 - c') 0, abs_nonneg B0, abs_nonneg c']
  have hmain : c' * α + ∫ p in E, φ s p ∂f ≤ ∫ p in E, Dq s p.1 ∂f := by
    have : ∫ p in E, (c' + φ s p) ∂f ≤ ∫ p in E, Dq s p.1 ∂f := by
      refine integral_mono ((integrable_const c').add hφI) hDqI fun p => ?_
      simp only [φ]; linarith [min_le_left (Dq s p.1 - c') 0]
    rwa [integral_add (integrable_const c') hφI, setIntegral_const, smul_eq_mul, mul_comm] at this
  have heq : ∫ p in E, (W p.1 (tl + s) - W p.1 tl) ∂f = s * ∫ p in E, Dq s p.1 ∂f := by
    rw [← integral_const_mul]
    congr 1; ext p; simp only [Dq]; field_simp
  rw [heq]
  have : c * α ≤ ∫ p in E, Dq s p.1 ∂f := by nlinarith
  exact mul_le_mul_of_nonneg_left this hs0.le

lemma t4a_measD (M : Model Θ) : MeasurableSet M.D :=
  (isClosed_stdSimplex ℝ Θ).measurableSet.prod measurableSet_Icc

/-- Tangent-line bound on the tail `{τ > a}`. -/
lemma t4a_tail (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (a : ℝ) (haT : a ∈ M.T) (W W1 W2 : (Θ → ℝ) → ℝ → ℝ)
    (hW : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (W μ) (W1 μ t) M.T t ∧ HasDerivWithinAt (W1 μ) (W2 μ t) M.T t)
    (hneg : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, W2 μ t < 0)
    (hWm : Measurable (Function.uncurry W)) (hWb : ∃ C, ∀ p ∈ M.D, |W p.1 p.2| ≤ C)
    (J : ℝ) (hJ : ∀ μ ∈ stdSimplex ℝ Θ, W1 μ a ≤ J) :
    -J * ∫ p in {p | a < p.2}, (p.2 - a) ∂f ≤
      ∫ p in {p | a < p.2}, (W p.1 a - W p.1 p.2) ∂f := by
  have := hf.1
  obtain ⟨C, hC⟩ := hWb
  have hD := reg_ae_D M f hf
  rw [← integral_const_mul]
  refine integral_mono_ae ?_ ?_ ?_
  · refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (measurable_snd.sub_const a).aestronglyMeasurable (M.Tbar + |a|) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hD] with p hp
    rw [Real.norm_eq_abs]
    have := hp.2.1; have := hp.2.2
    rw [abs_le]; constructor <;> linarith [abs_nonneg a, le_abs_self a, neg_abs_le a]
  · refine Integrable.of_bound
      ((hWm.comp (measurable_fst.prodMk measurable_const)).sub hWm).aestronglyMeasurable (2 * C) ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hD] with p hp
    rw [Real.norm_eq_abs]
    have h1 := hC (p.1, a) ⟨hp.1, haT⟩
    have h2 := hC p hp
    simp only at h1
    show |W p.1 a - W p.1 p.2| ≤ 2 * C
    calc |W p.1 a - W p.1 p.2| ≤ |W p.1 a| + |W p.1 p.2| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  · rw [Filter.EventuallyLE, ae_restrict_iff' (t4a_measA a)]
    filter_upwards [hD] with p hp hpA
    have hpA' : a < p.2 := hpA
    obtain ⟨-, -, htan, -⟩ := concave_calc M hM (W p.1) (W1 p.1) (W2 p.1) (hW p.1 hp.1) (hneg p.1 hp.1)
    have h1 := htan a haT p.2 hp.2
    have h2 := hJ p.1 hp.1
    have h3 : (p.2 - a) * W1 p.1 a ≤ (p.2 - a) * J :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith

lemma t4a_cvg (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (tl a s ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) (hta : tl + s ≤ a)
    (hTs : tl + s ≤ M.Tbar) (haT : a ∈ M.T) (t : ℝ) :
    M.contValue (truncate (t4a_g0 f tl s) a ρ) t = M.contValue f t +
      ∫ p in {p | p.2 = tl}, ((if t < tl + s then M.U p.1 (tl + s) else 0) -
        (if t < tl then M.U p.1 tl else 0)) ∂f +
      ρ * ∫ p in {p | a < p.2}, ((if t < a then M.U p.1 a else 0) -
        (if t < p.2 then M.U p.1 p.2 else 0)) ∂f := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  rw [t4a_cv, t4a_cv, t4a_formula M f hf tl a s ρ hρ0 hρ1 hs hta hTs haT _
    (Measurable.ite (t4a_measA t)
      (show Measurable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) from hM.U_meas) measurable_const)
    ⟨max C 0, fun p hp => by
      split_ifs
      · exact (hC p hp).trans (le_max_left _ _)
      · simp⟩]
  have e1 : ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = tl},
      ((if t < (shiftT s p).2 then M.U (shiftT s p).1 (shiftT s p).2 else 0) -
        (if t < p.2 then M.U p.1 p.2 else 0)) ∂f =
      ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = tl}, ((if t < tl + s then M.U p.1 (tl + s) else 0) -
        (if t < tl then M.U p.1 tl else 0)) ∂f :=
    setIntegral_congr_fun (t4a_measE tl) fun p (hp : p.2 = tl) => by simp only [shiftT, hp]
  rw [e1]; rfl

lemma t4a_cbg (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (tl a s ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hs : 0 ≤ s) (hta : tl + s ≤ a)
    (hTs : tl + s ≤ M.Tbar) (haT : a ∈ M.T) (t : ℝ) (θ : Θ) :
    contBelief (truncate (t4a_g0 f tl s) a ρ) t θ = contBelief f t θ +
      ∫ p in {p | p.2 = tl}, ((if t < tl + s then p.1 θ else 0) -
        (if t < tl then p.1 θ else 0)) ∂f +
      ρ * ∫ p in {p | a < p.2}, ((if t < a then p.1 θ else 0) -
        (if t < p.2 then p.1 θ else 0)) ∂f := by
  rw [t4a_cb, t4a_cb, t4a_formula M f hf tl a s ρ hρ0 hρ1 hs hta hTs haT _
    (Measurable.ite (t4a_measA t) (reg_meas_coord θ) measurable_const)
    ⟨1, fun p hp => by
      split_ifs
      · have := mem_Icc_of_mem_stdSimplex hp.1 θ
        rw [abs_le]; constructor <;> linarith [this.1, this.2]
      · simp⟩]
  have e1 : ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = tl},
      ((if t < (shiftT s p).2 then (shiftT s p).1 θ else 0) -
        (if t < p.2 then p.1 θ else 0)) ∂f =
      ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = tl}, ((if t < tl + s then p.1 θ else 0) -
        (if t < tl then p.1 θ else 0)) ∂f :=
    setIntegral_congr_fun (t4a_measE tl) fun p (hp : p.2 = tl) => by simp only [shiftT, hp]
  rw [e1]; rfl

lemma t4a_intU (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (c : ℝ) (hc : c ∈ M.T) :
    Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 c) f := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  refine reg_integrable_bdd M f hf _
    ((show Measurable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) from hM.U_meas).comp
      (measurable_fst.prodMk measurable_const)) C ?_
  filter_upwards [reg_ae_D M f hf] with p hp using hC (p.1, c) ⟨hp.1, hc⟩

lemma t4a_occ (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hfΔ : M.InDeltaMu0 f) (hocc : M.OCC f) (tl a s ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hs0 : 0 < s) (hsa : tl + s ≤ a) (hTs : tl + s ≤ M.Tbar) (haT : a ∈ M.T)
    (htlT : tl ∈ M.T)
    (hIAU0 : 0 ≤ ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (M.U p.1 a - M.U p.1 p.2) ∂f)
    (hQ : 0 ≤ ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = tl}, (M.U p.1 (tl + s) - M.U p.1 tl) ∂f +
      ρ * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (M.U p.1 a - M.U p.1 p.2) ∂f) :
    M.OCC (truncate (t4a_g0 f tl s) a ρ) := by
  have := hfΔ.1
  set g := truncate (t4a_g0 f tl s) a ρ with hg
  set E : Set ((Θ → ℝ) × ℝ) := {p | p.2 = tl} with hE
  set A : Set ((Θ → ℝ) × ℝ) := {p | a < p.2} with hA
  have hUs_int : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 (tl + s)) f :=
    t4a_intU M hM f hfΔ _ ⟨by linarith [htlT.1], hTs⟩
  have hUtl_int : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 tl) f := t4a_intU M hM f hfΔ _ htlT
  set IE := ∫ p in E, (M.U p.1 (tl + s) - M.U p.1 tl) ∂f with hIE
  set IA := ∫ p in A, (M.U p.1 a - M.U p.1 p.2) ∂f with hIA
  have hIEsplit : IE = ∫ p in E, M.U p.1 (tl + s) ∂f - ∫ p in E, M.U p.1 tl ∂f :=
    integral_sub hUs_int.integrableOn hUtl_int.integrableOn
  have hbelf := contBelief_nonneg M f hfΔ
  intro t ht
  have htT : t ∈ M.T := ⟨ht.1, ht.2.le⟩
  have hcv := t4a_cvg M hM f hfΔ tl a s ρ hρ0 hρ1 hs0.le hsa hTs haT t
  have hcb := t4a_cbg M f hfΔ tl a s ρ hρ0 hρ1 hs0.le hsa hTs haT t
  have hsf := hocc t ht
  unfold slack at hsf ⊢
  rcases lt_or_ge t tl with h1 | h1
  · -- before the atom
    have hA1 : ∫ p in A, ((if t < a then M.U p.1 a else 0) -
        (if t < p.2 then M.U p.1 p.2 else 0)) ∂f = IA :=
      setIntegral_congr_fun (t4a_measA a) fun p (hp : a < p.2) => by
        simp only [if_pos (show t < a by linarith), if_pos (show t < p.2 by linarith)]
    simp only [if_pos (show t < tl + s by linarith), if_pos h1] at hcv
    rw [hA1] at hcv
    have hcbe : contBelief g t = contBelief f t := by
      funext θ
      rw [hcb θ]
      simp only [if_pos (show t < tl + s by linarith), if_pos h1, sub_self, integral_zero,
        add_zero]
      have : ∫ p in A, ((if t < a then p.1 θ else 0) - (if t < p.2 then p.1 θ else 0)) ∂f
          = 0 := integral_eq_zero_of_ae <| (ae_restrict_iff' (t4a_measA a)).2 <|
        Filter.Eventually.of_forall fun p (hp : a < p.2) => by
          simp only [if_pos (show t < a by linarith), if_pos (show t < p.2 by linarith),
            sub_self, Pi.zero_apply]
      rw [this, mul_zero, add_zero]
    rw [hcbe, hcv, ← hIE]
    linarith
  rcases lt_or_ge t (tl + s) with h2 | h2
  · -- during the delay
    have hA1 : ∫ p in A, ((if t < a then M.U p.1 a else 0) -
        (if t < p.2 then M.U p.1 p.2 else 0)) ∂f = IA :=
      setIntegral_congr_fun (t4a_measA a) fun p (hp : a < p.2) => by
        simp only [if_pos (show t < a by linarith), if_pos (show t < p.2 by linarith)]
    simp only [if_pos h2, if_neg (not_lt.2 h1), sub_zero] at hcv
    rw [hA1] at hcv
    set e : Θ → ℝ := fun θ => ∫ p in E, p.1 θ ∂f with he
    have hcbe : contBelief g t = contBelief f t + e := by
      funext θ
      rw [hcb θ]
      simp only [if_pos h2, if_neg (not_lt.2 h1), sub_zero, Pi.add_apply, he]
      have : ∫ p in A, ((if t < a then p.1 θ else 0) - (if t < p.2 then p.1 θ else 0)) ∂f
          = 0 := integral_eq_zero_of_ae <| (ae_restrict_iff' (t4a_measA a)).2 <|
        Filter.Eventually.of_forall fun p (hp : a < p.2) => by
          simp only [if_pos (show t < a by linarith), if_pos (show t < p.2 by linarith),
            sub_self, Pi.zero_apply]
      rw [this, mul_zero, add_zero]
    have hsub := reg_uhom_subadd M hM t htT (contBelief f t) e (hbelf t).1
      (reg_setBelief M f hfΔ E).1
    have hjen := reg_uhom_setIntegral_le M hM f hfΔ t htT E
    have hmono : ∫ p in E, M.U p.1 t ∂f ≤ ∫ p in E, M.U p.1 tl ∂f := by
      refine integral_mono_ae (t4a_intU M hM f hfΔ t htT).integrableOn hUtl_int.integrableOn ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [reg_ae_simplex M f hfΔ] with p hp
      exact hM.U_antitone p.1 hp htlT htT h1
    rw [hcbe, hcv]
    linarith
  rcases lt_or_ge t a with h3 | h3
  · -- after the delay, before a
    have hA1 : ∫ p in A, ((if t < a then M.U p.1 a else 0) -
        (if t < p.2 then M.U p.1 p.2 else 0)) ∂f = IA :=
      setIntegral_congr_fun (t4a_measA a) fun p (hp : a < p.2) => by
        simp only [if_pos (show t < a by linarith), if_pos (show t < p.2 by linarith)]
    simp only [if_neg (not_lt.2 h2), if_neg (not_lt.2 h1), sub_self, integral_zero,
      add_zero] at hcv
    rw [hA1] at hcv
    have hcbe : contBelief g t = contBelief f t := by
      funext θ
      rw [hcb θ]
      simp only [if_neg (not_lt.2 h2), if_neg (not_lt.2 h1), sub_self, integral_zero,
        add_zero]
      have : ∫ p in A, ((if t < a then p.1 θ else 0) - (if t < p.2 then p.1 θ else 0)) ∂f
          = 0 := integral_eq_zero_of_ae <| (ae_restrict_iff' (t4a_measA a)).2 <|
        Filter.Eventually.of_forall fun p (hp : a < p.2) => by
          simp only [if_pos (show t < a by linarith), if_pos (show t < p.2 by linarith),
            sub_self, Pi.zero_apply]
      rw [this, mul_zero, add_zero]
    rw [hcbe, hcv]
    nlinarith [mul_nonneg hρ0 hIAU0]
  · -- after a: scaled by 1 - ρ
    have hA1 : ∫ p in A, ((if t < a then M.U p.1 a else 0) -
        (if t < p.2 then M.U p.1 p.2 else 0)) ∂f = - M.contValue f t := by
      rw [t4a_cv, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := A) (fun p (hp : p ∉ A) => if_neg (by
          simp only [hA, mem_setOf_eq, not_lt] at hp; linarith)), ← integral_neg]
      refine setIntegral_congr_fun (t4a_measA a) fun p _ => ?_
      simp only [if_neg (not_lt.2 h3), zero_sub]
    simp only [if_neg (not_lt.2 h2),
      if_neg (not_lt.2 h1), sub_self, integral_zero, add_zero] at hcv
    rw [hA1] at hcv
    have hcbe : contBelief g t = (1 - ρ) • contBelief f t := by
      funext θ
      rw [hcb θ]
      simp only [if_neg (not_lt.2 h2), if_neg (not_lt.2 h1), sub_self, integral_zero,
        add_zero, Pi.smul_apply, smul_eq_mul]
      have : ∫ p in A, ((if t < a then p.1 θ else 0) - (if t < p.2 then p.1 θ else 0)) ∂f
          = - contBelief f t θ := by
        rw [t4a_cb, ← setIntegral_eq_integral_of_forall_compl_eq_zero
          (s := A) (fun p (hp : p ∉ A) => if_neg (by
            simp only [hA, mem_setOf_eq, not_lt] at hp; linarith)), ← integral_neg]
        refine setIntegral_congr_fun (t4a_measA a) fun p _ => ?_
        simp only [if_neg (not_lt.2 h3), zero_sub]
      rw [this]; ring
    rw [hcbe, hcv, uhom_smul M _ (hbelf t).1 _ (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 1 - ρ by linarith) hsf]

theorem case_atom_proof {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f) (a : ℝ)
    (ha1 : Model.infTime f < a) (ha2 : a < Model.supTime f)
    (JV yV JU yU : ℝ) (hV' : JV < yV) (hU' : JU < yU)
    (hJ : ∀ μ ∈ stdSimplex ℝ Θ, V1 μ a ≤ JV ∧ yV ≤ V1 μ (Model.infTime f) ∧
      U1 μ a ≤ JU ∧ yU ≤ U1 μ (Model.infTime f))
    (hatom : 0 < f {p | p.2 = Model.infTime f}) : False := by
  obtain ⟨⟨hfΔ, hocc⟩, hopt⟩ := hf
  have := hfΔ.1
  obtain ⟨htlT, -, -, -⟩ := infTime_props M hM f hfΔ
  obtain ⟨hsupT, -, -⟩ := supTime_props M hM f hfΔ
  set tl := Model.infTime f with htl
  have haT : a ∈ M.T := ⟨by linarith [htlT.1], by linarith [hsupT.2]⟩
  have htlTb : tl < M.Tbar := by linarith [hsupT.2]
  set E : Set ((Θ → ℝ) × ℝ) := {p | p.2 = tl} with hE
  set A : Set ((Θ → ℝ) × ℝ) := {p | a < p.2} with hA
  set α := f.real E with hα
  have hαpos : 0 < α := by
    rw [hα, measureReal_def]; exact ENNReal.toReal_pos hatom.ne' (measure_ne_top f E)
  have hD := reg_ae_D M f hfΔ
  obtain ⟨CU, hCU⟩ := hM.U_bdd
  -- tail
  set Dtail := ∫ p in A, (p.2 - a) ∂f with hDt
  have hApos : 0 < f A := tail_pos M hM f hfΔ a ha2
  have hDpos : 0 < Dtail := by
    have hint : Integrable (fun p : (Θ → ℝ) × ℝ => p.2 - a) (f.restrict A) := by
      refine Integrable.of_bound (measurable_snd.sub_const a).aestronglyMeasurable
        (M.Tbar + |a|) ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [hD] with p hp
      rw [Real.norm_eq_abs]
      have := hp.2.1; have := hp.2.2
      rw [abs_le]; constructor <;> linarith [abs_nonneg a, le_abs_self a, neg_abs_le a]
    have hnn : 0 ≤ᵐ[f.restrict A] (fun p : (Θ → ℝ) × ℝ => p.2 - a) := by
      rw [Filter.EventuallyLE, ae_restrict_iff' (t4a_measA a)]
      exact Filter.Eventually.of_forall fun p (hp : a < p.2) => by simp; linarith
    rw [hDt, integral_pos_iff_support_of_nonneg_ae hnn hint,
      Measure.restrict_apply' (t4a_measA a)]
    have : Function.support (fun p : (Θ → ℝ) × ℝ => p.2 - a) ∩ A = A := by
      ext p; simp only [mem_inter_iff, Function.mem_support, hA, mem_setOf_eq]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by linarith, h⟩
    rw [this]; exact hApos
  -- choice of s
  have hdU := t4a_dq M hM M.U U1 U2 hU (fun μ hμ t ht => (hcurv μ hμ t ht).2) hM.U_meas
    hM.U_bdd f hfΔ tl htlT htlTb ((JU + yU) / 2) yU (by linarith)
    (fun μ hμ => (hJ μ hμ).2.2.2)
  have hdV := t4a_dq M hM M.V V1 V2 hV (fun μ hμ t ht => (hcurv μ hμ t ht).1) hM.V_meas
    hM.V_bdd f hfΔ tl htlT htlTb ((JV + yV) / 2) yV (by linarith)
    (fun μ hμ => (hJ μ hμ).2.1)
  have hpos : 0 < min (a - tl) (Dtail / α) := lt_min (by linarith) (div_pos hDpos hαpos)
  obtain ⟨s, ⟨hsU, hsV⟩, hsI⟩ := ((hdU.and hdV).and (Ioo_mem_nhdsGT hpos)).exists
  have hs0 : 0 < s := hsI.1
  have hsa : tl + s ≤ a := by linarith [min_le_left (a - tl) (Dtail / α), hsI.2]
  have hsD : α * s ≤ Dtail := by
    have : s < Dtail / α := lt_of_lt_of_le hsI.2 (min_le_right _ _)
    rw [lt_div_iff₀ hαpos] at this; linarith
  have hTs : tl + s ≤ M.Tbar := by linarith [haT.2]
  set ρ := α * s / Dtail with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by rw [hρ, div_le_one hDpos]; exact hsD
  have hρD : ρ * Dtail = α * s := by rw [hρ]; field_simp
  set g := truncate (t4a_g0 f tl s) a ρ with hg
  have hF := fun h hm hb => t4a_formula M f hfΔ tl a s ρ hρ0 hρ1 hs0.le hsa hTs haT h hm hb
  have hgfin : IsFiniteMeasure g := truncate_isFinite _ a ρ
  -- tail bounds
  have hIAU := t4a_tail M hM f hfΔ a haT M.U U1 U2 hU (fun μ hμ t ht => (hcurv μ hμ t ht).2)
    hM.U_meas hM.U_bdd JU (fun μ hμ => (hJ μ hμ).2.2.1)
  have hIAV := t4a_tail M hM f hfΔ a haT M.V V1 V2 hV (fun μ hμ t ht => (hcurv μ hμ t ht).1)
    hM.V_meas hM.V_bdd JV (fun μ hμ => (hJ μ hμ).1)
  rw [← hDt] at hIAU hIAV
  have hIAU0 : 0 ≤ ∫ p in A, (M.U p.1 a - M.U p.1 p.2) ∂f := by
    refine integral_nonneg_of_ae ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' (t4a_measA a)]
    filter_upwards [hD] with p hp (hpA : a < p.2)
    simp only [Pi.zero_apply, sub_nonneg]
    exact hM.U_antitone p.1 hp.1 haT hp.2 hpA.le
  -- feasibility
  have hprob : IsProbabilityMeasure g := ⟨by
    rw [hg, truncate_univ _ a ρ hρ0 hρ1]; unfold t4a_g0
    rw [Measure.add_apply, Measure.map_apply (t4a_meas_shift s) MeasurableSet.univ]
    simp only [preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [add_comm, measure_add_measure_compl (t4a_measE tl)]; exact measure_univ⟩
  have hgD : g M.Dᶜ = 0 := by
    have h := hF (M.Dᶜ.indicator (1 : (Θ → ℝ) × ℝ → ℝ))
      (measurable_const.indicator (t4a_measD M).compl)
      ⟨1, fun p hp => by simp [Set.indicator_apply, hp]⟩
    rw [integral_indicator_one (t4a_measD M).compl, integral_indicator_one (t4a_measD M).compl]
      at h
    have hE0 : ∫ p in E, (M.Dᶜ.indicator (1 : (Θ → ℝ) × ℝ → ℝ) (shiftT s p) -
        M.Dᶜ.indicator (1 : (Θ → ℝ) × ℝ → ℝ) p) ∂f = 0 := by
      refine integral_eq_zero_of_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' (t4a_measE tl)]
      filter_upwards [hD] with p hp (hpE : p.2 = tl)
      have hs' : shiftT s p ∈ M.D := ⟨hp.1, by simp only [shiftT]; linarith [hp.2.1],
        by simp only [shiftT]; linarith⟩
      simp [Set.indicator_apply, hp, hs']
    have hA0 : ∫ p in A, (M.Dᶜ.indicator (1 : (Θ → ℝ) × ℝ → ℝ) (setTime a p) -
        M.Dᶜ.indicator (1 : (Θ → ℝ) × ℝ → ℝ) p) ∂f = 0 := by
      refine integral_eq_zero_of_ae ?_
      refine ae_restrict_of_ae ?_
      filter_upwards [hD] with p hp
      have hs' : setTime a p ∈ M.D := ⟨hp.1, haT⟩
      simp [Set.indicator_apply, hp, hs']
    rw [hE0, hA0, measureReal_def, measureReal_def, hfΔ.2.1] at h
    simp only [ENNReal.toReal_zero, add_zero, mul_zero] at h
    exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (measure_ne_top _ _)
  have hgmean : ∀ θ, ∫ p, p.1 θ ∂g = M.μ0 θ := by
    intro θ
    have h := hF (fun p => p.1 θ) (reg_meas_coord θ) ⟨1, fun p hp => by
      have := mem_Icc_of_mem_stdSimplex hp.1 θ
      rw [abs_le]; constructor <;> linarith [this.1, this.2]⟩
    simp only [shiftT, setTime, sub_self, integral_zero, mul_zero, add_zero] at h
    rw [h, hfΔ.2.2 θ]
  have hgΔ : M.InDeltaMu0 g := ⟨hprob, hgD, hgmean⟩
  -- the margin Q
  have hUs_int : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 (tl + s)) f :=
    t4a_intU M hM f hfΔ _ ⟨by linarith [htlT.1], hTs⟩
  have hUtl_int : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 tl) f := t4a_intU M hM f hfΔ _ htlT
  set IE := ∫ p in E, (M.U p.1 (tl + s) - M.U p.1 tl) ∂f with hIE
  set IA := ∫ p in A, (M.U p.1 a - M.U p.1 p.2) ∂f with hIA
  have hQ : 0 ≤ IE + ρ * IA := by
    have h1 : ρ * (-JU * Dtail) ≤ ρ * IA := mul_le_mul_of_nonneg_left hIAU hρ0
    have h3 : ρ * (-JU * Dtail) = -JU * (α * s) := by rw [← hρD]; ring
    have hp : 0 ≤ s * α * ((JU + yU) / 2 - JU) :=
      mul_nonneg (mul_nonneg hs0.le hαpos.le) (by linarith)
    have : s * ((JU + yU) / 2 * α) ≤ IE := hsU
    nlinarith
  have hIEsplit : IE = ∫ p in E, M.U p.1 (tl + s) ∂f - ∫ p in E, M.U p.1 tl ∂f :=
    integral_sub hUs_int.integrableOn hUtl_int.integrableOn
  have hbelf := contBelief_nonneg M f hfΔ
  -- obedience of g
  have hocc_g : M.OCC g := t4a_occ M hM f hfΔ hocc tl a s ρ hρ0 hρ1 hs0 hsa hTs haT htlT hIAU0 hQ
  -- value
  have hval := hF (fun p => M.V p.1 p.2) hM.V_meas hM.V_bdd
  simp only [shiftT, setTime] at hval
  have hVE : ∫ p in E, (M.V p.1 (p.2 + s) - M.V p.1 p.2) ∂f =
      ∫ p in E, (M.V p.1 (tl + s) - M.V p.1 tl) ∂f :=
    setIntegral_congr_fun (t4a_measE tl) fun p (hp : p.2 = tl) => by simp only [hp]
  rw [hVE] at hval
  have h1 : ρ * (-JV * Dtail) ≤ ρ * ∫ p in A, (M.V p.1 a - M.V p.1 p.2) ∂f :=
    mul_le_mul_of_nonneg_left hIAV hρ0
  have h3 : ρ * (-JV * Dtail) = -JV * (α * s) := by rw [← hρD]; ring
  have hp : 0 < s * α * ((JV + yV) / 2 - JV) :=
    mul_pos (mul_pos hs0 hαpos) (by linarith)
  have hle := hopt g ⟨hgΔ, hocc_g⟩
  have : s * ((JV + yV) / 2 * α) ≤ ∫ p in E, (M.V p.1 (tl + s) - M.V p.1 tl) ∂f := hsV
  nlinarith

end PersuasionStopping.T4

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T4
open Model PersuasionStopping.T3
variable {Θ : Type} [Fintype Θ]

/-- The case-B competitor: remove `B`, add mass `m` at `q1`, truncate at `a` with weight `ρ`,
then mix with weight `κ` with a point mass at `q2`. -/
noncomputable def t4bG (f : Measure ((Θ → ℝ) × ℝ)) (B : Set ((Θ → ℝ) × ℝ)) (m : ℝ)
    (q1 q2 : (Θ → ℝ) × ℝ) (a ρ κ : ℝ) : Measure ((Θ → ℝ) × ℝ) :=
  ENNReal.ofReal (1 - κ) • truncate (f.restrict Bᶜ + ENNReal.ofReal m • Measure.dirac q1) a ρ +
    ENNReal.ofReal κ • Measure.dirac q2

lemma t4b_measD (M : Model Θ) : MeasurableSet M.D :=
  (isClosed_stdSimplex ℝ Θ).measurableSet.prod measurableSet_Icc

lemma t4b_meas_setTime (a : ℝ) : Measurable (setTime (Θ := Θ) a) :=
  measurable_fst.prodMk measurable_const

lemma t4b_integrable (M : Model Θ) (ν : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure ν]
    (hν : ν M.Dᶜ = 0) (h : (Θ → ℝ) × ℝ → ℝ) (hm : Measurable h) (C : ℝ)
    (hC : ∀ p ∈ M.D, |h p| ≤ C) : Integrable h ν := by
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  have h0 : ∀ᵐ p ∂ν, p ∈ M.D := by rw [ae_iff]; simpa [Set.compl_def] using hν
  filter_upwards [h0] with p hp
  simpa [Real.norm_eq_abs] using hC p hp

/-- Mass of `D`-complement under `f|Bᶜ + m δ_{q1}`. -/
lemma t4b_g1_D (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (m : ℝ) (q1 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) :
    (f.restrict Bᶜ + ENNReal.ofReal m • Measure.dirac q1) M.Dᶜ = 0 := by
  rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ (t4b_measD M).compl]
  simp only [Set.indicator, Set.mem_compl_iff, hq1, not_true_eq_false, if_false, smul_zero,
    add_zero]
  rw [Measure.restrict_apply (t4b_measD M).compl]
  exact measure_mono_null Set.inter_subset_left hf.2.1

lemma t4b_g1_finite (f : Measure ((Θ → ℝ) × ℝ)) [IsFiniteMeasure f] (B : Set ((Θ → ℝ) × ℝ))
    (m : ℝ) (q1 : (Θ → ℝ) × ℝ) :
    IsFiniteMeasure (f.restrict Bᶜ + ENNReal.ofReal m • Measure.dirac q1) := by
  constructor
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ q1),
    mul_one]
  exact ENNReal.add_lt_top.2 ⟨measure_lt_top _ _, ENNReal.ofReal_lt_top⟩

lemma t4b_trunc_D (M : Model Θ) (g : Measure ((Θ → ℝ) × ℝ)) (hg : g M.Dᶜ = 0) (a ρ : ℝ)
    (haT : a ∈ M.T) : truncate g a ρ M.Dᶜ = 0 := by
  have hmD := (t4b_measD M).compl
  rw [truncate, Measure.add_apply, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.restrict_apply hmD, Measure.restrict_apply hmD,
    Measure.map_apply (t4b_meas_setTime a) hmD, Measure.restrict_apply (t4b_measD M |>.compl.preimage
      (t4b_meas_setTime a))]
  have e1 : g (M.Dᶜ ∩ {p | p.2 ≤ a}) = 0 := measure_mono_null Set.inter_subset_left hg
  have e2 : g (M.Dᶜ ∩ {p | a < p.2}) = 0 := measure_mono_null Set.inter_subset_left hg
  have e3 : g (setTime a ⁻¹' M.Dᶜ ∩ {p | a < p.2}) = 0 := by
    refine measure_mono_null (fun p hp => ?_) hg
    intro hpD
    exact hp.1 ⟨hpD.1, haT⟩
  rw [e1, e2, e3]; simp

/-- General integral formula for the case-B competitor. -/
lemma t4b_integral (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a)
    (h : (Θ → ℝ) × ℝ → ℝ) (hm' : Measurable h) (C : ℝ) (hC : ∀ p ∈ M.D, |h p| ≤ C) :
    ∫ p, h p ∂(t4bG f B m q1 q2 a ρ κ) =
      (1 - κ) * (∫ p, h p ∂f - ∫ p in B, h p ∂f + m * h q1 +
        ρ * ∫ p in {p | a < p.2}, (h (setTime a p) - h p) ∂f) + κ * h q2 := by
  haveI := hf.1
  set g1 := f.restrict Bᶜ + ENNReal.ofReal m • Measure.dirac q1 with hg1
  have hg1D : g1 M.Dᶜ = 0 := t4b_g1_D M f hf B m q1 hq1
  haveI : IsFiniteMeasure g1 := t4b_g1_finite f B m q1
  haveI : IsFiniteMeasure (truncate g1 a ρ) := truncate_isFinite g1 a ρ
  have hi : Integrable h g1 := t4b_integrable M g1 hg1D h hm' C hC
  have hi' : Integrable (fun p => h (setTime a p)) (g1.restrict {p | a < p.2}) := by
    haveI : IsFiniteMeasure (g1.restrict {p | a < p.2}) := inferInstance
    refine t4b_integrable M _ (measure_mono_null (fun p hp => hp) ?_) _
      (hm'.comp (t4b_meas_setTime a)) C (fun p hp => hC _ ⟨hp.1, haT⟩)
    rw [Measure.restrict_apply (t4b_measD M).compl]
    exact measure_mono_null (fun p hp => hp.1) hg1D
  -- truncation part
  have htr := integral_truncate g1 a ρ hρ0 hρ1 h hm' hi hi'
  -- tail integral against g1 equals tail integral against f
  have hmeasT : MeasurableSet {p : (Θ → ℝ) × ℝ | a < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hrest : g1.restrict {p | a < p.2} = f.restrict {p | a < p.2} := by
    rw [hg1, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hmeasT]
    have h1 : {p : (Θ → ℝ) × ℝ | a < p.2} ∩ Bᶜ = {p | a < p.2} := by
      ext p; constructor
      · exact fun hp => hp.1
      · intro hp; exact ⟨hp, fun hpB => absurd (show p.2 ≤ a from hBa hpB) (not_le.2 hp)⟩
    have h2 : (Measure.dirac q1).restrict {p : (Θ → ℝ) × ℝ | a < p.2} = 0 := by
      rw [Measure.restrict_eq_zero, Measure.dirac_apply' _ hmeasT]
      simp [Set.indicator, not_lt.2 hq1a]
    rw [h1, h2, smul_zero, add_zero]
  have hfi : Integrable h f := t4b_integrable M f hf.2.1 h hm' C hC
  have hg1int : ∫ p, h p ∂g1 = ∫ p, h p ∂f - ∫ p in B, h p ∂f + m * h q1 := by
    rw [hg1, integral_add_measure hfi.restrict (by
        refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
        exact integrable_dirac (by simp)), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal hm, smul_eq_mul]
    have := integral_add_compl hB hfi
    linarith
  rw [t4bG, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    htr, hrest, hg1int, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hκ0]
  · simp only [smul_eq_mul]
  · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
    exact t4b_integrable M _ (t4b_trunc_D M g1 hg1D a ρ haT) h hm' C hC
  · exact Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top


/-- Chord-Lipschitz bound for the homogeneous extension (NOTES_R4 Step 2d). -/
lemma t4b_chord (M : Model Θ) (hM : M.Standing) (t : ℝ) (ht : t ∈ M.T) (C : ℝ)
    (hC : ∀ x : Θ → ℝ, (∀ θ, 0 ≤ x θ) → |M.Uhom x t| ≤ C * ∑ θ, x θ) (hC0 : 0 ≤ C)
    (x e : Θ → ℝ) (c δ : ℝ) (hc : 0 < c) (hx : ∀ θ, 0 ≤ x θ) (hxS : ∀ θ, e θ ≠ 0 → c ≤ x θ)
    (hsumx : ∑ θ, x θ ≤ 1) (hsume : ∑ θ, e θ = 0) (hδ : 0 ≤ δ) (he : ∀ θ, |e θ| ≤ δ)
    (hδc : δ ≤ c / 2) : M.Uhom (x + e) t ≤ M.Uhom x t + 2 * C * δ / c := by
  rcases hδ.lt_or_eq with hδp | hδ0
  · set Λ := c / δ with hΛ
    have hΛ2 : 2 ≤ Λ := by rw [hΛ, le_div_iff₀ hδp]; linarith
    have hΛp : 0 < Λ := by linarith
    have hmem0 : x ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} := hx
    have hmemΛ : x + Λ • e ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} := by
      intro θ
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases h0 : e θ = 0
      · rw [h0, mul_zero, add_zero]; exact hx θ
      · have h1 := hxS θ h0
        have h2 : |Λ * e θ| ≤ c := by
          rw [abs_mul, abs_of_pos hΛp]
          calc Λ * |e θ| ≤ Λ * δ := mul_le_mul_of_nonneg_left (he θ) hΛp.le
            _ = c := by rw [hΛ]; field_simp
        linarith [neg_abs_le (Λ * e θ)]
    have hconv := (uhom_convexOn M hM t ht).2 hmem0 hmemΛ
      (show (0:ℝ) ≤ 1 - 1/Λ by rw [sub_nonneg, div_le_one hΛp]; linarith)
      (show (0:ℝ) ≤ 1/Λ by positivity) (show (1 - 1/Λ) + 1/Λ = (1:ℝ) by ring)
    have hpt : (1 - 1/Λ) • x + (1/Λ) • (x + Λ • e) = x + e := by
      funext θ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
    rw [hpt] at hconv
    simp only [smul_eq_mul] at hconv
    have hb1 : M.Uhom (x + Λ • e) t ≤ C * ∑ θ, x θ := by
      have := (abs_le.1 (hC _ hmemΛ)).2
      have hs : ∑ θ, (x + Λ • e) θ = ∑ θ, x θ := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsume, mul_zero, add_zero]
      rwa [hs] at this
    have hb0 : -(C * ∑ θ, x θ) ≤ M.Uhom x t := (abs_le.1 (hC _ hmem0)).1
    have hsx : 0 ≤ ∑ θ, x θ := Finset.sum_nonneg fun θ _ => hx θ
    have hCx : C * ∑ θ, x θ ≤ C := by nlinarith
    -- φ(1) ≤ φ(0) + (φ(Λ) - φ(0))/Λ ≤ φ(0) + 2C/Λ
    have key : M.Uhom (x + e) t ≤ M.Uhom x t + (1/Λ) * (2 * C) := by
      have : M.Uhom (x + e) t ≤ M.Uhom x t + (1/Λ) * (M.Uhom (x + Λ • e) t - M.Uhom x t) := by
        linarith
      have h3 : (1/Λ) * (M.Uhom (x + Λ • e) t - M.Uhom x t) ≤ (1/Λ) * (2 * C) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have : (1/Λ) * (2 * C) = 2 * C * δ / c := by rw [hΛ]; field_simp
    linarith
  · subst hδ0
    have he0 : e = 0 := funext fun θ => abs_nonpos_iff.1 (he θ)
    simp [he0]

lemma t4b_setInt_eq (ν : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) (h : (Θ → ℝ) × ℝ → ℝ) :
    ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, h p ∂ν = ∫ p, (if t < p.2 then h p else 0) ∂ν := by
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_snd)]
  rfl

lemma t4b_cv (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) (t : ℝ) (hq2t : q2.2 ≤ t) :
    M.contValue (t4bG f B m q1 q2 a ρ κ) t =
      (1 - κ) * (M.contValue f t - ∫ p in B, (if t < p.2 then M.U p.1 p.2 else 0) ∂f +
        m * (if t < q1.2 then M.U q1.1 q1.2 else 0) +
        ρ * ∫ p in {p | a < p.2}, ((if t < a then M.U p.1 a else 0) -
          (if t < p.2 then M.U p.1 p.2 else 0)) ∂f) := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  have hmeas : Measurable (fun p : (Θ → ℝ) × ℝ => if t < p.2 then M.U p.1 p.2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) hM.U_meas measurable_const
  have hb : ∀ p ∈ M.D, |(if t < p.2 then M.U p.1 p.2 else 0)| ≤ |C| := by
    intro p hp; split_ifs
    · exact (hC p hp).trans (le_abs_self C)
    · simp
  rw [contValue, t4b_setInt_eq, t4b_integral M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1
    hκ0 hκ1 hBa hq1a _ hmeas |C| hb, contValue, t4b_setInt_eq f t (fun p => M.U p.1 p.2)]
  simp only [setTime, not_lt.2 hq2t, if_false, mul_zero, add_zero]
  rfl

lemma t4b_cb (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) (t : ℝ) (hq2t : q2.2 ≤ t) (θ : Θ) :
    contBelief (t4bG f B m q1 q2 a ρ κ) t θ =
      (1 - κ) * (contBelief f t θ - ∫ p in B, (if t < p.2 then p.1 θ else 0) ∂f +
        m * (if t < q1.2 then q1.1 θ else 0) +
        ρ * ∫ p in {p | a < p.2}, ((if t < a then p.1 θ else 0) -
          (if t < p.2 then p.1 θ else 0)) ∂f) := by
  have hmeas : Measurable (fun p : (Θ → ℝ) × ℝ => if t < p.2 then p.1 θ else 0) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((measurable_pi_apply θ).comp measurable_fst) measurable_const
  have hb : ∀ p ∈ M.D, |(if t < p.2 then p.1 θ else (0:ℝ))| ≤ 1 := by
    intro p hp; split_ifs
    · have := mem_Icc_of_mem_stdSimplex hp.1 θ
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    · simp
  rw [contBelief, t4b_setInt_eq, t4b_integral M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1
    hκ0 hκ1 hBa hq1a _ hmeas 1 hb, contBelief, t4b_setInt_eq f t (fun p => p.1 θ)]
  simp only [setTime, not_lt.2 hq2t, if_false, mul_zero, add_zero]
  rfl

lemma t4b_intf (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (h : (Θ → ℝ) × ℝ → ℝ) (hm : Measurable h) (C : ℝ) (hC : ∀ p ∈ M.D, |h p| ≤ C) :
    Integrable h f := by
  haveI := hf.1; exact t4b_integrable M f hf.2.1 h hm C hC

lemma t4b_aeD_restrict (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (S : Set ((Θ → ℝ) × ℝ)) (hS : MeasurableSet S) :
    ∀ᵐ p ∂(f.restrict S), p ∈ S ∧ p ∈ M.D := by
  filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (reg_ae_D M f hf)] with p h1 h2
  exact ⟨h1, h2⟩

/-- Late-truncation bound: `∫_{τ>a} (W(μ,a) − W(μ,τ)) ≥ −J ∫_{τ>a} (τ − a)`. -/
lemma t4b_late (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (W : (Θ → ℝ) × ℝ → ℝ) (hWm : Measurable W) (K : ℝ) (hK : ∀ p ∈ M.D, |W p| ≤ K)
    (a : ℝ) (haT : a ∈ M.T) (J : ℝ)
    (hJ : ∀ p ∈ M.D, a < p.2 → -((p.2 - a) * J) ≤ W (setTime a p) - W p) :
    -(J * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f) ≤
      ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (W (setTime a p) - W p) ∂f := by
  have hS : MeasurableSet {p : (Θ → ℝ) × ℝ | a < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hi1 : Integrable (fun p : (Θ → ℝ) × ℝ => p.2 - a) f :=
    t4b_intf M f hf _ (measurable_snd.sub measurable_const) (M.Tbar + |a|) (fun p hp => by
      have := hp.2; simp only [Model.T, mem_Icc] at this
      calc |p.2 - a| ≤ |p.2| + |a| := abs_sub _ _
        _ ≤ M.Tbar + |a| := by rw [abs_of_nonneg this.1]; linarith [this.2])
  have hi2 : Integrable (fun p : (Θ → ℝ) × ℝ => W (setTime a p) - W p) f :=
    t4b_intf M f hf _ ((hWm.comp (t4b_meas_setTime a)).sub hWm) (K + K) (fun p hp => by
      have h1 := hK _ (show setTime a p ∈ M.D from ⟨hp.1, haT⟩)
      have h2 := hK p hp
      exact (abs_sub _ _).trans (add_le_add h1 h2))
  rw [← integral_const_mul, ← integral_neg]
  · refine integral_mono_ae ?_ hi2.restrict ?_
    · exact (hi1.restrict.const_mul J).neg
    · filter_upwards [t4b_aeD_restrict M f hf _ hS] with p hp
      have := hJ p hp.2 hp.1
      simpa [mul_comm] using this

/-- `∫_B W ≤ f(B) (W0 + η)` when `W ≤ W0 + η` on `B ∩ D`. -/
lemma t4b_setInt_le (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B)
    (W : (Θ → ℝ) × ℝ → ℝ) (hWm : Measurable W) (K : ℝ) (hK : ∀ p ∈ M.D, |W p| ≤ K)
    (c : ℝ) (hc : ∀ p ∈ B, p ∈ M.D → W p ≤ c) :
    ∫ p in B, W p ∂f ≤ f.real B * c := by
  haveI := hf.1
  rw [← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_ae (t4b_intf M f hf W hWm K hK).restrict (integrable_const c) ?_
  filter_upwards [t4b_aeD_restrict M f hf B hB] with p hp
  exact hc p hp.1 hp.2

lemma t4b_int_bound (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (W : (Θ → ℝ) × ℝ → ℝ) (hWm : Measurable W) (K : ℝ) (hK : ∀ p ∈ M.D, |W p| ≤ K) :
    |∫ p, W p ∂f| ≤ K := by
  haveI := hf.1
  have h := norm_integral_le_of_norm_le_const (μ := f) (f := W) (C := K) (by
    filter_upwards [reg_ae_D M f hf] with p hp
    simpa [Real.norm_eq_abs] using hK p hp)
  simpa [Real.norm_eq_abs, probReal_univ] using h

/-- Generic gain: the competitor strictly increases `∫ W`. -/
lemma t4b_gain (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B)
    (W : (Θ → ℝ) × ℝ → ℝ) (hWm : Measurable W) (K : ℝ) (hK : ∀ p ∈ M.D, |W p| ≤ K)
    (a : ℝ) (haT : a ∈ M.T) (q1 q2 : (Θ → ℝ) × ℝ) (hq2 : q2 ∈ M.D)
    (J y κw η s m ρ κ W0 : ℝ)
    (hmB : f.real B = m) (hBW : ∀ p ∈ B, p ∈ M.D → W p ≤ W0 + η)
    (hq1 : W0 + s * (y - κw / 4) ≤ W q1)
    (hlate : ∀ p ∈ M.D, a < p.2 → -((p.2 - a) * J) ≤ W (setTime a p) - W p)
    (hκw : κw = y - J) (hκwpos : 0 < κw) (hη : η ≤ s * κw / 8) (hs : 0 < s) (hmpos : 0 < m)
    (hρ : ρ * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f = m * s) (hρ0 : 0 ≤ ρ)
    (hκ0 : 0 ≤ κ) (hκ12 : κ ≤ 1 / 2) (hκK : 2 * K * κ ≤ m * s * κw / 8) :
    ∫ p, W p ∂f < (1 - κ) * (∫ p, W p ∂f - ∫ p in B, W p ∂f + m * W q1 +
      ρ * ∫ p in {p | a < p.2}, (W (setTime a p) - W p) ∂f) + κ * W q2 := by
  have hB1 := t4b_setInt_le M f hf B hB W hWm K hK (W0 + η) hBW
  rw [hmB] at hB1
  have hL := t4b_late M f hf W hWm K hK a haT J hlate
  set L := ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (W (setTime a p) - W p) ∂f
  set Dt := ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f
  have hρL : -(J * (m * s)) ≤ ρ * L := by
    have := mul_le_mul_of_nonneg_left hL hρ0
    rw [← hρ]; linarith
  set X := -∫ p in B, W p ∂f + m * W q1 + ρ * L with hX
  have hX1 : m * (s * κw * 5 / 8) ≤ X := by
    have h1 : m * (W0 + s * (y - κw / 4)) ≤ m * W q1 := mul_le_mul_of_nonneg_left hq1 hmpos.le
    have h2 : m * (s * κw * 5 / 8) ≤ m * (s * κw * 3 / 4 - η) :=
      mul_le_mul_of_nonneg_left (by linarith) hmpos.le
    have h3 : m * (s * κw * 3 / 4 - η) = m * (W0 + s * (y - κw / 4)) - m * (W0 + η) - J * (m * s) := by
      rw [hκw]; ring
    linarith
  have hXpos : 0 ≤ X := le_trans (by positivity) hX1
  have hW2 := hK q2 hq2
  have hWf := t4b_int_bound M f hf W hWm K hK
  have hA : X / 2 ≤ (1 - κ) * X := by nlinarith
  have hC : -(2 * K) * κ ≤ (W q2 - ∫ p, W p ∂f) * κ := by
    apply mul_le_mul_of_nonneg_right _ hκ0
    have := abs_le.1 hW2; have := abs_le.1 hWf; linarith
  have hmsk : 0 < m * s * κw := by positivity
  have : ∫ p, W p ∂f - ∫ p in B, W p ∂f + m * W q1 + ρ * L = ∫ p, W p ∂f + X := by rw [hX]; ring
  rw [this]
  nlinarith

/-- Probability of the competitor. -/
lemma t4b_prob (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m) (hmB : f.real B = m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) :
    IsProbabilityMeasure (t4bG f B m q1 q2 a ρ κ) := by
  haveI := hf.1
  have h := t4b_integral M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a
    (fun _ => (1:ℝ)) measurable_const 1 (fun _ _ => by simp)
  simp only [integral_const, smul_eq_mul, mul_one, setIntegral_const, probReal_univ, hmB,
    sub_self, integral_zero, mul_zero, add_zero] at h
  have hr : (f.restrict B).real univ = m := by
    rw [measureReal_def, Measure.restrict_apply_univ]; exact hmB
  rw [hr] at h
  rw [isProbabilityMeasure_iff_real, h]; ring

lemma t4b_D (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (m : ℝ)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T) :
    (t4bG f B m q1 q2 a ρ κ) M.Dᶜ = 0 := by
  rw [t4bG, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    t4b_trunc_D M _ (t4b_g1_D M f hf B m q1 hq1) a ρ haT,
    Measure.dirac_apply' _ (t4b_measD M).compl]
  simp [Set.indicator, hq2]

lemma t4b_restrict_full (ν : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) (hν : ν {p | p.2 ≤ t} = 0)
    (h : (Θ → ℝ) × ℝ → ℝ) :
    ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, h p ∂ν = ∫ p, h p ∂ν := by
  rw [Measure.restrict_eq_self_of_ae_mem]
  rw [ae_iff]; simpa [not_lt] using hν

/-- Before every time used by the competitor, nothing has stopped. -/
lemma t4b_null (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m) (hmB : f.real B = m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) (t : ℝ) (hfnull : f {p | p.2 ≤ t} = 0)
    (ht1 : t < q1.2) (ht2 : t < q2.2) (hta : t < a) :
    (t4bG f B m q1 q2 a ρ κ) {p | p.2 ≤ t} = 0 := by
  haveI := hf.1
  haveI := t4b_prob M f hf B hB m hm hmB q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a
  have hS : MeasurableSet {p : (Θ → ℝ) × ℝ | p.2 ≤ t} := measurableSet_le measurable_snd measurable_const
  have h := t4b_integral M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a
    ({p | p.2 ≤ t}.indicator 1) ((measurable_const).indicator hS) 1
    (fun p _ => by by_cases hp : p ∈ {p : (Θ → ℝ) × ℝ | p.2 ≤ t} <;> simp [hp])
  have hae : {p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator (1 : (Θ → ℝ) × ℝ → ℝ) =ᵐ[f] (0 : (Θ → ℝ) × ℝ → ℝ) := by
    have := (measure_eq_zero_iff_ae_notMem).1 hfnull
    filter_upwards [this] with p hp
    have h' : ¬ p.2 ≤ t := hp
    simp [Set.indicator, h']
  have e1 : ∫ p, {p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator (1 : (Θ → ℝ) × ℝ → ℝ) p ∂f = 0 :=
    integral_eq_zero_of_ae hae
  have e2 : ∫ p in B, {p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator (1 : (Θ → ℝ) × ℝ → ℝ) p ∂f = 0 :=
    integral_eq_zero_of_ae (ae_restrict_of_ae hae)
  have e3 : ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2},
      ({p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator (1 : (Θ → ℝ) × ℝ → ℝ) (setTime a p) -
        {p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator 1 p) ∂f = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with p hp
    rw [hp]
    have : setTime a p ∉ {p : (Θ → ℝ) × ℝ | p.2 ≤ t} := by
      simp only [setTime, Set.mem_ofPred_eq, not_le]; exact hta
    simp [Set.indicator_of_notMem this]
  have e4 : {p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator (1 : (Θ → ℝ) × ℝ → ℝ) q1 = 0 :=
    Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_le]; exact ht1) (1 : (Θ → ℝ) × ℝ → ℝ)
  have e5 : {p : (Θ → ℝ) × ℝ | p.2 ≤ t}.indicator (1 : (Θ → ℝ) × ℝ → ℝ) q2 = 0 :=
    Set.indicator_of_notMem (by simp only [Set.mem_ofPred_eq, not_le]; exact ht2) (1 : (Θ → ℝ) × ℝ → ℝ)
  rw [e1, e2, e3, e4, e5, integral_indicator_one hS] at h
  simp only [sub_self, mul_zero, add_zero] at h
  exact (measureReal_eq_zero_iff).1 h

lemma t4b_ite_ind (t : ℝ) (h : (Θ → ℝ) × ℝ → ℝ) :
    (fun p : (Θ → ℝ) × ℝ => if t < p.2 then h p else 0) = {p | t < p.2}.indicator h := by
  funext p; by_cases hp : t < p.2 <;> simp [Set.indicator, hp]

lemma t4b_lateA (f : Measure ((Θ → ℝ) × ℝ)) (a t : ℝ) (hat : a ≤ t)
    (h h' : (Θ → ℝ) × ℝ → ℝ) :
    ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, ((if t < a then h' p else 0) -
      (if t < p.2 then h p else 0)) ∂f = -∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, h p ∂f := by
  simp only [not_lt.2 hat, if_false, zero_sub]
  rw [integral_neg, t4b_ite_ind t h,
    setIntegral_indicator (measurableSet_lt measurable_const measurable_snd)]
  congr 3
  ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq]
  exact ⟨fun hp => hp.2, fun hp => ⟨lt_of_le_of_lt hat hp, hp⟩⟩

lemma t4b_lateB (f : Measure ((Θ → ℝ) × ℝ)) (a t : ℝ) (hta : t < a)
    (h h' : (Θ → ℝ) × ℝ → ℝ) :
    ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, ((if t < a then h' p else 0) -
      (if t < p.2 then h p else 0)) ∂f = ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (h' p - h p) ∂f := by
  refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_snd) ?_
  intro p hp
  have : t < p.2 := lt_trans hta hp
  simp [hta, this]

lemma t4b_Bzero (f : Measure ((Θ → ℝ) × ℝ)) (B : Set ((Θ → ℝ) × ℝ)) (t : ℝ)
    (hBt : B ⊆ {p | p.2 ≤ t}) (h : (Θ → ℝ) × ℝ → ℝ) :
    ∫ p in B, (if t < p.2 then h p else 0) ∂f = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero (fun p hp => by simp [not_lt.2 (show p.2 ≤ t from hBt hp)])

/-- Slack of a measure whose continuation value/belief are `(1-κ)` times given ones. -/
lemma t4b_slack_eq (M : Model Θ) (g : Measure ((Θ → ℝ) × ℝ)) (hg : M.InDeltaMu0 g) (t κ CV : ℝ)
    (CB : Θ → ℝ) (hκ1 : κ < 1) (hcv : M.contValue g t = (1 - κ) * CV)
    (hcb : ∀ θ, contBelief g t θ = (1 - κ) * CB θ) :
    M.slack g t = (1 - κ) * (CV - M.Uhom CB t) := by
  have hpos : 0 < 1 - κ := by linarith
  have hCB : ∀ θ, 0 ≤ CB θ := fun θ => by
    have := (contBelief_nonneg M g hg t).1 θ
    rw [hcb] at this
    exact nonneg_of_mul_nonneg_right (by linarith) hpos
  have : contBelief g t = (1 - κ) • CB := by funext θ; rw [hcb]; rfl
  rw [slack, this, uhom_smul M CB hCB _ hpos.le, hcv]; ring

/-- OCC for the competitor at times `t ≥ a`. -/
lemma t4b_occ_iv (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) (t : ℝ) (hq2t : q2.2 ≤ t)
    (hg : M.InDeltaMu0 (t4bG f B m q1 q2 a ρ κ)) (hκ1' : κ < 1) (ht : t ∈ M.T)
    (hat : a ≤ t) (hsf : 0 ≤ M.slack f t) :
    0 ≤ M.slack (t4bG f B m q1 q2 a ρ κ) t := by
  have hBt : B ⊆ {p | p.2 ≤ t} := fun p hp => le_trans (show p.2 ≤ a from hBa hp) hat
  have hq1t : ¬ t < q1.2 := not_lt.2 (le_trans hq1a hat)
  have hcv := t4b_cv M hM f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a t hq2t
  rw [t4b_Bzero f B t hBt, t4b_lateA f a t hat] at hcv
  simp only [hq1t, if_false, mul_zero, add_zero, sub_zero] at hcv
  have hcb : ∀ θ, contBelief (t4bG f B m q1 q2 a ρ κ) t θ =
      (1 - κ) * ((1 - ρ) * contBelief f t θ) := by
    intro θ
    have h := t4b_cb M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a t hq2t θ
    rw [t4b_Bzero f B t hBt, t4b_lateA f a t hat] at h
    simp only [hq1t, if_false, mul_zero, add_zero, sub_zero] at h
    rw [h]; simp only [contBelief]; ring
  have hcv' : M.contValue (t4bG f B m q1 q2 a ρ κ) t = (1 - κ) * ((1 - ρ) * M.contValue f t) := by
    rw [hcv]; simp only [contValue]; ring
  rw [t4b_slack_eq M _ hg t κ _ _ hκ1' hcv' hcb]
  have hsm : (fun θ => (1 - ρ) * contBelief f t θ) = (1 - ρ) • contBelief f t := by
    funext θ; rfl
  rw [hsm, uhom_smul M _ (contBelief_nonneg M f hf t).1 _ (by linarith)]
  have : (1 - ρ) * M.contValue f t - (1 - ρ) * M.Uhom (contBelief f t) t =
      (1 - ρ) * M.slack f t := by rw [slack]; ring
  rw [this]
  exact mul_nonneg (by linarith) (mul_nonneg (by linarith) hsf)

/-- OCC for the competitor at times `t ∈ [t̲+s, a)`. -/
lemma t4b_occ_iii (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) (t : ℝ) (hq2t : q2.2 ≤ t)
    (hg : M.InDeltaMu0 (t4bG f B m q1 q2 a ρ κ)) (hκ1' : κ < 1)
    (hq1t : q1.2 ≤ t) (hBt : B ⊆ {p | p.2 ≤ t}) (hta : t < a)
    (hanti : ∀ p ∈ M.D, a < p.2 → M.U p.1 p.2 ≤ M.U p.1 a) (hsf : 0 ≤ M.slack f t) :
    0 ≤ M.slack (t4bG f B m q1 q2 a ρ κ) t := by
  have hq1t' : ¬ t < q1.2 := not_lt.2 hq1t
  have hcv := t4b_cv M hM f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a t hq2t
  rw [t4b_Bzero f B t hBt, t4b_lateB f a t hta] at hcv
  simp only [hq1t', if_false, mul_zero, add_zero, sub_zero] at hcv
  have hcb : ∀ θ, contBelief (t4bG f B m q1 q2 a ρ κ) t θ = (1 - κ) * contBelief f t θ := by
    intro θ
    have h := t4b_cb M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a t hq2t θ
    rw [t4b_Bzero f B t hBt, t4b_lateB f a t hta] at h
    simp only [hq1t', if_false, mul_zero, add_zero, sub_zero, sub_self, integral_zero] at h
    exact h
  rw [t4b_slack_eq M _ hg t κ _ _ hκ1' hcv hcb]
  have hL : 0 ≤ ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (M.U p.1 a - M.U p.1 p.2) ∂f := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [t4b_aeD_restrict M f hf _ (measurableSet_lt measurable_const measurable_snd)]
      with p hp
    have := hanti p hp.2 hp.1
    simp only [Pi.zero_apply]; linarith
  have : M.contValue f t + ρ * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (M.U p.1 a - M.U p.1 p.2) ∂f
      - M.Uhom (contBelief f t) t = M.slack f t +
        ρ * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (M.U p.1 a - M.U p.1 p.2) ∂f := by
    rw [slack]; ring
  rw [this]
  exact mul_nonneg (by linarith) (add_nonneg hsf (mul_nonneg hρ0 hL))

/-- OCC for the competitor at times `t ∈ [t̲, t̲+s)` (NOTES_R4 Step 5). -/
lemma t4b_occ_ii (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hm : 0 ≤ m)
    (q1 q2 : (Θ → ℝ) × ℝ) (hq1 : q1 ∈ M.D) (hq2 : q2 ∈ M.D) (a ρ κ : ℝ) (haT : a ∈ M.T)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hBa : B ⊆ {p | p.2 ≤ a}) (hq1a : q1.2 ≤ a) (t : ℝ) (hq2t : q2.2 ≤ t)
    (hg : M.InDeltaMu0 (t4bG f B m q1 q2 a ρ κ)) (hκ1' : κ < 1)
    (ht : t ∈ M.T) (htq1 : t < q1.2) (hta : t < a)
    (tl : ℝ) (htlT : tl ∈ M.T) (htlt : tl ≤ t)
    (K : ℝ) (hK0 : 0 ≤ K) (hKt : ∀ x : Θ → ℝ, (∀ θ, 0 ≤ x θ) → |M.Uhom x t| ≤ K * ∑ θ, x θ)
    (c0 r : ℝ) (hc0 : 0 < c0) (hr0 : 0 ≤ r) (hrm : r * m ≤ c0 / 4)
    (hx : ∀ θ, M.μ0 θ ≠ 0 → c0 / 2 ≤ contBelief f t θ)
    (hface : ∀ θ, M.μ0 θ = 0 → q1.1 θ = 0 ∧ ∀ᵐ p ∂f, p.1 θ = 0)
    (hBr : ∀ p ∈ B, ∀ θ, |p.1 θ - q1.1 θ| ≤ r) (hmB : f.real B = m)
    (U0 η s yU JU κU : ℝ) (hU0 : U0 = M.U q1.1 tl)
    (hBU : ∀ p ∈ B, p ∈ M.D → M.U p.1 p.2 ≤ U0 + η)
    (hq1U : U0 + s * (yU - κU / 4) ≤ M.U q1.1 q1.2)
    (hlate : ∀ p ∈ M.D, a < p.2 → -((p.2 - a) * JU) ≤ M.U p.1 a - M.U p.1 p.2)
    (hκU : κU = yU - JU) (hκUpos : 0 < κU) (hη0 : 0 ≤ η) (hη : η ≤ s * κU / 8) (hs : 0 < s)
    (hρ : ρ * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f = m * s)
    (hKr : 2 * K * (r * m) / (c0 / 2) ≤ m * s * κU / 8)
    (hsf : 0 ≤ M.slack f t) :
    0 ≤ M.slack (t4bG f B m q1 q2 a ρ κ) t := by
  haveI := hf.1
  obtain ⟨CU, hCU⟩ := hM.U_bdd
  have hSa : MeasurableSet {p : (Θ → ℝ) × ℝ | a < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hSt : MeasurableSet {p : (Θ → ℝ) × ℝ | t < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hcv := t4b_cv M hM f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a t hq2t
  rw [t4b_lateB f a t hta] at hcv
  simp only [htq1, if_true] at hcv
  have hcb : ∀ θ, contBelief (t4bG f B m q1 q2 a ρ κ) t θ = (1 - κ) *
      (contBelief f t θ - ∫ p in B, (if t < p.2 then p.1 θ else 0) ∂f + m * q1.1 θ) := by
    intro θ
    have h := t4b_cb M f hf B hB m hm q1 q2 hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1 hBa hq1a t hq2t θ
    rw [t4b_lateB f a t hta] at h
    simp only [htq1, if_true, sub_self, integral_zero, mul_zero, add_zero] at h
    exact h
  rw [t4b_slack_eq M _ hg t κ _ _ hκ1' hcv hcb]
  refine mul_nonneg (by linarith) ?_
  -- notation
  set x := contBelief f t with hxdef
  set mg := ∫ p in B, (if t < p.2 then (1:ℝ) else 0) ∂f with hmg
  set e : Θ → ℝ := fun θ => ∫ p in B, (if t < p.2 then q1.1 θ - p.1 θ else 0) ∂f with he
  have hxnn := contBelief_nonneg M f hf t
  have hq1s := hq1.1
  have hcoordD : ∀ p ∈ M.D, ∀ θ, 0 ≤ p.1 θ ∧ p.1 θ ≤ 1 := fun p hp θ =>
    ⟨(mem_Icc_of_mem_stdSimplex hp.1 θ).1, (mem_Icc_of_mem_stdSimplex hp.1 θ).2⟩
  have hm1 : Measurable (fun p : (Θ → ℝ) × ℝ => if t < p.2 then (1:ℝ) else 0) :=
    Measurable.ite hSt measurable_const measurable_const
  have hmμ : ∀ θ, Measurable (fun p : (Θ → ℝ) × ℝ => if t < p.2 then p.1 θ else 0) := fun θ =>
    Measurable.ite hSt (reg_meas_coord θ) measurable_const
  have hmφ : ∀ θ, Measurable (fun p : (Θ → ℝ) × ℝ => if t < p.2 then q1.1 θ - p.1 θ else 0) :=
    fun θ => Measurable.ite hSt (measurable_const.sub (reg_meas_coord θ)) measurable_const
  have hb1 : ∀ p ∈ M.D, |(if t < p.2 then (1:ℝ) else 0)| ≤ 1 := fun p _ => by
    split_ifs <;> simp
  have hbμ : ∀ θ, ∀ p ∈ M.D, |(if t < p.2 then p.1 θ else 0)| ≤ 1 := fun θ p hp => by
    split_ifs
    · rw [abs_le]; constructor <;> linarith [hcoordD p hp θ]
    · simp
  have hbφ : ∀ θ, ∀ p ∈ M.D, |(if t < p.2 then q1.1 θ - p.1 θ else 0)| ≤ 2 := fun θ p hp => by
    split_ifs
    · rw [abs_le]; constructor <;> linarith [hcoordD p hp θ, hcoordD q1 hq1 θ]
    · simp
  have hint1 := (t4b_intf M f hf _ hm1 1 hb1).restrict (s := B)
  have hintμ := fun θ => (t4b_intf M f hf _ (hmμ θ) 1 (hbμ θ)).restrict (s := B)
  have hintφ := fun θ => (t4b_intf M f hf _ (hmφ θ) 2 (hbφ θ)).restrict (s := B)
  -- decomposition of the continuation belief
  have hdecomp : (fun θ => x θ - ∫ p in B, (if t < p.2 then p.1 θ else 0) ∂f + m * q1.1 θ) =
      (x + e) + (m - mg) • q1.1 := by
    funext θ
    have hpt : (fun p : (Θ → ℝ) × ℝ => if t < p.2 then q1.1 θ - p.1 θ else 0) =
        fun p => q1.1 θ * (if t < p.2 then (1:ℝ) else 0) - (if t < p.2 then p.1 θ else 0) := by
      funext p; split_ifs <;> ring
    have : e θ = q1.1 θ * mg - ∫ p in B, (if t < p.2 then p.1 θ else 0) ∂f := by
      simp only [he]; rw [hpt, integral_sub ((hint1).const_mul _) (hintμ θ), integral_const_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]; ring
  rw [hdecomp]
  -- facts on mg and e
  have hmg0 : 0 ≤ mg := integral_nonneg fun p => by simp only; split_ifs <;> norm_num
  have hmgm : mg ≤ m := by
    have := t4b_setInt_le M f hf B hB _ hm1 1 hb1 1 (fun p _ _ => by split_ifs <;> norm_num)
    rw [hmB] at this; linarith
  have he_bd : ∀ θ, |e θ| ≤ r * m := by
    intro θ
    have h1 := t4b_setInt_le M f hf B hB _ (hmφ θ) 2 (hbφ θ) r (fun p hp _ => by
      split_ifs
      · have := hBr p hp θ; rw [abs_le] at this; linarith
      · exact hr0)
    have h2 := t4b_setInt_le M f hf B hB _ (hmφ θ).neg 2 (fun p hp => by
      rw [Pi.neg_apply, abs_neg]; exact hbφ θ p hp) r (fun p hp _ => by
      simp only [Pi.neg_apply]
      split_ifs
      · have := hBr p hp θ; rw [abs_le] at this; linarith
      · simp [hr0])
    rw [hmB] at h1 h2
    have h3 : ∫ p in B, (-fun p : (Θ → ℝ) × ℝ => if t < p.2 then q1.1 θ - p.1 θ else 0) p ∂f =
        -e θ := by simp only [Pi.neg_apply, he]; exact integral_neg _
    rw [h3] at h2
    rw [abs_le]; constructor <;> linarith
  have hsume : ∑ θ, e θ = 0 := by
    simp only [he]
    rw [← integral_finsetSum _ (fun θ _ => hintφ θ)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (reg_ae_D M f hf)] with p hp
    simp only [Pi.zero_apply]
    split_ifs
    · rw [Finset.sum_sub_distrib, hq1s.2, hp.1.2, sub_self]
    · simp
  have heface : ∀ θ, M.μ0 θ = 0 → e θ = 0 := by
    intro θ h0
    obtain ⟨hq0, hae⟩ := hface θ h0
    simp only [he]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with p hp
    simp [hq0, hp]
  have hxS : ∀ θ, e θ ≠ 0 → c0 / 2 ≤ x θ := fun θ hne =>
    hx θ (fun h0 => hne (heface θ h0))
  have hxe : ∀ θ, 0 ≤ (x + e) θ := by
    intro θ
    simp only [Pi.add_apply]
    by_cases h0 : e θ = 0
    · rw [h0, add_zero]; exact hxnn.1 θ
    · have := hxS θ h0; have := (abs_le.1 (he_bd θ)).1; linarith
  have hq1nn : ∀ θ, 0 ≤ ((m - mg) • q1.1) θ := fun θ =>
    mul_nonneg (by linarith) (hq1s.1 θ)
  have hsub := reg_uhom_subadd M hM t ht (x + e) ((m - mg) • q1.1) hxe hq1nn
  have hch := t4b_chord M hM t ht K hKt hK0 x e (c0 / 2) (r * m) (by positivity) hxnn.1 hxS
    hxnn.2 hsume (mul_nonneg hr0 hm) he_bd (by linarith)
  have hsm : M.Uhom ((m - mg) • q1.1) t = (m - mg) * M.U q1.1 t := by
    rw [uhom_smul M q1.1 hq1s.1 (m - mg) (by linarith) t, reg_uhom_simplex M hq1s t]
  have hanti : M.U q1.1 t ≤ U0 := by
    rw [hU0]; exact hM.U_antitone q1.1 hq1s htlT ht htlt
  have hanti' : (m - mg) * M.U q1.1 t ≤ (m - mg) * U0 :=
    mul_le_mul_of_nonneg_left hanti (by linarith)
  -- the removed continuation value
  have hBint : ∫ p in B, (if t < p.2 then M.U p.1 p.2 else 0) ∂f ≤ (U0 + η) * mg := by
    rw [hmg, ← integral_const_mul]
    refine integral_mono_ae ?_ (hint1.const_mul _) ?_
    · exact (t4b_intf M f hf _ (Measurable.ite hSt hM.U_meas measurable_const) |CU| (fun p hp => by
        split_ifs
        · exact (hCU p hp).trans (le_abs_self _)
        · simp)).restrict
    · filter_upwards [t4b_aeD_restrict M f hf B hB] with p hp
      split_ifs
      · simpa using hBU p hp.1 hp.2
      · simp
  -- the late gain
  have hL := t4b_late M f hf (fun p => M.U p.1 p.2) hM.U_meas CU hCU a haT JU hlate
  simp only [setTime] at hL
  have hρL : -(JU * (m * s)) ≤ ρ * ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2},
      (M.U p.1 a - M.U p.1 p.2) ∂f := by
    have := mul_le_mul_of_nonneg_left hL hρ0
    rw [← hρ]; linarith
  -- assemble
  have hslf : 0 ≤ M.contValue f t - M.Uhom x t := hsf
  have hq1m : m * (U0 + s * (yU - κU / 4)) ≤ m * M.U q1.1 q1.2 :=
    mul_le_mul_of_nonneg_left hq1U hm
  have hηm : η * mg ≤ η * m := mul_le_mul_of_nonneg_left hmgm hη0
  have hηm' : m * η ≤ m * (s * κU / 8) := mul_le_mul_of_nonneg_left hη hm
  have hy : m * (s * yU) = m * (s * κU) + JU * (m * s) := by rw [hκU]; ring
  have hmsk : 0 ≤ m * (s * κU) := mul_nonneg hm (mul_nonneg hs.le hκUpos.le)
  nlinarith

lemma t4b_c0 (M : Model Θ) (hM : M.Standing) :
    ∃ c0 : ℝ, 0 < c0 ∧ ∀ θ, M.μ0 θ ≠ 0 → c0 ≤ M.μ0 θ := by
  classical
  have hp := hM.prior_mem
  set S := Finset.univ.filter (fun θ => 0 < M.μ0 θ)
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : ∀ θ, M.μ0 θ = 0 := fun θ => by
      have h1 := hp.1 θ
      by_contra h2
      have : θ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne h1 (Ne.symm h2)⟩
      rw [h] at this; exact absurd this (Finset.notMem_empty _)
    have h1 := hp.2; simp [this] at h1
  refine ⟨S.inf' hne M.μ0, (Finset.lt_inf'_iff hne).2 fun θ hθ => (Finset.mem_filter.1 hθ).2,
    fun θ hθ => Finset.inf'_le M.μ0 (show θ ∈ S from Finset.mem_filter.2 ⟨Finset.mem_univ θ,
      lt_of_le_of_ne (hp.1 θ) (Ne.symm hθ)⟩)⟩

lemma t4b_face (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (q : (Θ → ℝ) × ℝ) (hq : InSupport f q) (hq1 : q.1 ∈ stdSimplex ℝ Θ) (θ : Θ)
    (h0 : M.μ0 θ = 0) : q.1 θ = 0 ∧ ∀ᵐ p ∂f, p.1 θ = 0 := by
  haveI := hf.1
  have hae : ∀ᵐ p ∂f, p.1 θ = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg_ae (f := fun p : (Θ → ℝ) × ℝ => p.1 θ)
      (by filter_upwards [reg_ae_simplex M f hf] with p hp using hp.1 θ)
      (reg_integrable_coord M f hf θ)).1 (by rw [hf.2.2 θ, h0])
    filter_upwards [h] with p hp using hp
  refine ⟨?_, hae⟩
  by_contra hne
  have hpos : 0 < q.1 θ := lt_of_le_of_ne (hq1.1 θ) (Ne.symm hne)
  have hO : IsOpen {p : (Θ → ℝ) × ℝ | q.1 θ / 2 < p.1 θ} :=
    isOpen_lt continuous_const ((continuous_apply θ).comp continuous_fst)
  have h1 := hq _ (hO.mem_nhds (by simp only [Set.mem_ofPred_eq]; linarith))
  have h2 : f {p : (Θ → ℝ) × ℝ | q.1 θ / 2 < p.1 θ} = 0 := by
    rw [ae_iff] at hae
    refine measure_mono_null (fun p hp => ?_) hae
    simp only [Set.mem_ofPred_eq] at hp ⊢
    linarith
  rw [h2] at h1; exact lt_irrefl _ h1

lemma t4b_cb_anti (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t t' : ℝ) (htt' : t ≤ t') (θ : Θ) : contBelief f t' θ ≤ contBelief f t θ := by
  refine setIntegral_mono_set (reg_integrable_coord M f hf θ).integrableOn ?_ ?_
  · filter_upwards [ae_restrict_of_ae (reg_ae_simplex M f hf)] with p hp using hp.1 θ
  · exact Filter.Eventually.of_forall (fun p (hp : t' < p.2) => (show t < p.2 from
      lt_of_le_of_lt htt' hp))

lemma t4b_dtail_pos (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (a : ℝ) (ha : a < Model.supTime f) :
    0 < ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f := by
  haveI := hf.1
  set a' := (a + Model.supTime f) / 2
  have ha' : a' < Model.supTime f := by simp only [a']; linarith
  have haa' : a < a' := by simp only [a']; linarith
  have hpos := tail_pos M hM f hf a' ha'
  have hS : MeasurableSet {p : (Θ → ℝ) × ℝ | a < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hS' : MeasurableSet {p : (Θ → ℝ) × ℝ | a' < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hint : Integrable (fun p : (Θ → ℝ) × ℝ => p.2 - a) f :=
    t4b_intf M f hf _ (measurable_snd.sub measurable_const) (M.Tbar + |a|) (fun p hp => by
      have := hp.2; simp only [Model.T, mem_Icc] at this
      calc |p.2 - a| ≤ |p.2| + |a| := abs_sub _ _
        _ ≤ M.Tbar + |a| := by rw [abs_of_nonneg this.1]; linarith [this.2])
  have h1 : ∫ p in {p : (Θ → ℝ) × ℝ | a' < p.2}, (p.2 - a) ∂f ≤
      ∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f := by
    refine setIntegral_mono_set hint.integrableOn ?_ ?_
    · filter_upwards [ae_restrict_mem hS] with p (hp : a < p.2); simp only [Pi.zero_apply]; linarith
    · exact Filter.Eventually.of_forall (fun p (hp : a' < p.2) => (show a < p.2 by linarith))
  have h2 : ∫ p in {p : (Θ → ℝ) × ℝ | a' < p.2}, (a' - a) ∂f ≤
      ∫ p in {p : (Θ → ℝ) × ℝ | a' < p.2}, (p.2 - a) ∂f := by
    refine integral_mono_ae (integrable_const _) hint.restrict ?_
    filter_upwards [ae_restrict_mem hS'] with p (hp : a' < p.2); linarith
  rw [setIntegral_const, smul_eq_mul] at h2
  have h3 : 0 < f.real {p : (Θ → ℝ) × ℝ | a' < p.2} :=
    ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have : 0 < f.real {p : (Θ → ℝ) × ℝ | a' < p.2} * (a' - a) := mul_pos h3 (by linarith)
  linarith

lemma t4b_choose_t1 (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (tl a : ℝ) (htlT : tl ∈ M.T) (htla : tl < a) (haT : a ∈ M.T) (P Q : ℝ → ℝ)
    (hP : ContinuousOn P M.T) (hQ : ContinuousOn Q M.T) (pv qv : ℝ) (hPv : pv < P tl)
    (hQv : qv < Q tl) (Dt : ℝ) (hDt : 0 < Dt) (c : ℝ) (hc : 0 < c)
    (hcb0 : contBelief f tl = M.μ0) :
    ∃ t1, tl < t1 ∧ t1 < a ∧ t1 < tl + Dt ∧ pv < P t1 ∧ qv < Q t1 ∧
      ∀ θ, M.μ0 θ - c < contBelief f t1 θ := by
  set F := 𝓝[Ioo tl a] tl
  have hF : F = 𝓝[>] tl := nhdsWithin_Ioo_eq_nhdsGT htla
  have hFT : F ≤ 𝓝[M.T] tl := nhdsWithin_mono _ (fun x hx =>
    ⟨le_trans htlT.1 hx.1.le, le_trans hx.2.le haT.2⟩)
  have hFI : F ≤ 𝓝[Ici tl] tl := nhdsWithin_mono _ (fun x hx => le_of_lt hx.1)
  have e1 : ∀ᶠ t in F, t ∈ Ioo tl a := self_mem_nhdsWithin
  have e2 : ∀ᶠ t in F, t < tl + Dt := by
    rw [hF]; filter_upwards [Ioo_mem_nhdsGT (show tl < tl + Dt by linarith)] with t ht
    exact ht.2
  have e3 : ∀ᶠ t in F, pv < P t :=
    (Filter.Tendsto.eventually (hP tl htlT) (lt_mem_nhds hPv)).filter_mono hFT
  have e4 : ∀ᶠ t in F, qv < Q t :=
    (Filter.Tendsto.eventually (hQ tl htlT) (lt_mem_nhds hQv)).filter_mono hFT
  have e5 : ∀ᶠ t in F, ∀ θ, M.μ0 θ - c < contBelief f t θ := by
    rw [Filter.eventually_all]
    intro θ
    have h := tendsto_pi_nhds.1 (contBelief_rightCont M f hf tl) θ
    rw [hcb0] at h
    exact (Filter.Tendsto.eventually h (lt_mem_nhds (show M.μ0 θ - c < M.μ0 θ by linarith))).filter_mono hFI
  haveI : F.NeBot := by rw [hF]; infer_instance
  obtain ⟨t1, h1, h2, h3, h4, h5⟩ := (e1.and (e2.and (e3.and (e4.and e5)))).exists
  exact ⟨t1, h1.1, h1.2, h2, h3, h4, h5⟩

lemma t4b_choose_eps (M : Model Θ) (h2 : M.Assumption2) (q : (Θ → ℝ) × ℝ) (hq : q ∈ M.D)
    (ηV ηU : ℝ) (hηV : 0 < ηV) (hηU : 0 < ηU) :
    ∃ ε > 0, ∀ p : (Θ → ℝ) × ℝ, dist p q < ε → p ∈ M.D →
      M.V p.1 p.2 < M.V q.1 q.2 + ηV ∧ M.U p.1 p.2 < M.U q.1 q.2 + ηU := by
  have hV : ∀ᶠ p in 𝓝[M.D] q, Function.uncurry M.V p < Function.uncurry M.V q + ηV :=
    h2.2.1 q hq _ (by linarith)
  have hU : ∀ᶠ p in 𝓝[M.D] q, Function.uncurry M.U p < Function.uncurry M.U q + ηU :=
    Filter.Tendsto.eventually (h2.1 q hq) (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hV.and hU))
  exact ⟨ε, hε, fun p hp hpD => h hp hpD⟩

lemma t4b_dfacts (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (B : Set ((Θ → ℝ) × ℝ)) (hB : MeasurableSet B) (m : ℝ) (hmB : f.real B = m)
    (μ' : Θ → ℝ) (hμ' : μ' ∈ stdSimplex ℝ Θ) (r : ℝ) (hr0 : 0 ≤ r)
    (hBr : ∀ p ∈ B, ∀ θ, |p.1 θ - μ' θ| ≤ r)
    (hface : ∀ θ, M.μ0 θ = 0 → μ' θ = 0 ∧ ∀ᵐ p ∂f, p.1 θ = 0) :
    (∑ θ, (m * μ' θ - ∫ p in B, p.1 θ ∂f) = 0) ∧
      (∀ θ, |m * μ' θ - ∫ p in B, p.1 θ ∂f| ≤ r * m) ∧
      (∀ θ, M.μ0 θ = 0 → m * μ' θ - ∫ p in B, p.1 θ ∂f = 0) := by
  haveI := hf.1
  have hcoordD : ∀ p ∈ M.D, ∀ θ, 0 ≤ p.1 θ ∧ p.1 θ ≤ 1 := fun p hp θ =>
    ⟨(mem_Icc_of_mem_stdSimplex hp.1 θ).1, (mem_Icc_of_mem_stdSimplex hp.1 θ).2⟩
  have hμ'01 := fun θ => mem_Icc_of_mem_stdSimplex hμ' θ
  have hmφ : ∀ θ, Measurable (fun p : (Θ → ℝ) × ℝ => μ' θ - p.1 θ) := fun θ =>
    measurable_const.sub (reg_meas_coord θ)
  have hbφ : ∀ θ, ∀ p ∈ M.D, |μ' θ - p.1 θ| ≤ 2 := fun θ p hp => by
    rw [abs_le]; constructor <;> linarith [hcoordD p hp θ, (hμ'01 θ).1, (hμ'01 θ).2]
  have hintφ := fun θ => (t4b_intf M f hf _ (hmφ θ) 2 (hbφ θ)).restrict (s := B)
  have hrep : ∀ θ, m * μ' θ - ∫ p in B, p.1 θ ∂f = ∫ p in B, (μ' θ - p.1 θ) ∂f := by
    intro θ
    rw [integral_sub (integrable_const _) (reg_integrable_coord M f hf θ).restrict,
      setIntegral_const, smul_eq_mul, hmB]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hrep]
    rw [← integral_finsetSum _ (fun θ _ => hintφ θ)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae (reg_ae_D M f hf)] with p hp
    rw [Finset.sum_sub_distrib, hμ'.2, hp.1.2, sub_self, Pi.zero_apply]
  · intro θ
    rw [hrep]
    have h1 := t4b_setInt_le M f hf B hB _ (hmφ θ) 2 (hbφ θ) r (fun p hp _ => by
      have := hBr p hp θ; rw [abs_le] at this; linarith)
    have h2 := t4b_setInt_le M f hf B hB _ (hmφ θ).neg 2 (fun p hp => by
      rw [Pi.neg_apply, abs_neg]; exact hbφ θ p hp) r (fun p hp _ => by
      simp only [Pi.neg_apply]
      have := hBr p hp θ; rw [abs_le] at this; linarith)
    rw [hmB] at h1 h2
    have h3 : ∫ p in B, (-fun p : (Θ → ℝ) × ℝ => μ' θ - p.1 θ) p ∂f =
        -∫ p in B, (μ' θ - p.1 θ) ∂f := by simp only [Pi.neg_apply]; exact integral_neg _
    rw [h3] at h2
    rw [abs_le]; constructor <;> linarith
  · intro θ h0
    obtain ⟨hq0, hae⟩ := hface θ h0
    rw [hrep]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae hae] with p hp
    simp [hq0, hp]

lemma t4b_mh (μ0 d : Θ → ℝ) (hμ0 : μ0 ∈ stdSimplex ℝ Θ) (c0 κ r m : ℝ) (hc0 : 0 < c0)
    (hκ : κ = 2 * r * m / c0) (hκpos : 0 < κ) (hκ1 : κ ≤ 1) (hd0 : ∑ θ, d θ = 0)
    (hdb : ∀ θ, |d θ| ≤ r * m) (hdf : ∀ θ, μ0 θ = 0 → d θ = 0)
    (hc0μ : ∀ θ, μ0 θ ≠ 0 → c0 ≤ μ0 θ) :
    (fun θ => μ0 θ - (1 - κ) / κ * d θ) ∈ stdSimplex ℝ Θ := by
  refine ⟨fun θ => ?_, ?_⟩
  · by_cases h0 : μ0 θ = 0
    · simp [h0, hdf θ h0]
    · have h1 := hc0μ θ h0
      have hk : 0 ≤ (1 - κ) / κ := div_nonneg (by linarith) hκpos.le
      have h2 : (1 - κ) / κ * d θ ≤ (1 - κ) / κ * (r * m) :=
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (hdb θ)) hk
      have h3 : (1 - κ) / κ * (r * m) = (1 - κ) * (c0 / 2) := by
        rw [hκ] at hκpos ⊢
        have : r * m ≠ 0 := by
          intro h; rw [show 2 * r * m = 2 * (r * m) by ring, h] at hκpos; simp at hκpos
        field_simp
        exact mul_div_cancel_left₀ _ this
      have h4 : (1 - κ) * (c0 / 2) ≤ c0 / 2 := by nlinarith
      linarith
  · simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hd0, mul_zero, sub_zero]
    exact hμ0.2

/-- Case B: no atom at `t̲` contradicts optimality (proof of `case_noatom`). -/
lemma case_noatom_proof {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f) (a : ℝ)
    (ha1 : Model.infTime f < a) (ha2 : a < Model.supTime f)
    (JV yV JU yU : ℝ) (hV' : JV < yV) (hU' : JU < yU)
    (hJ : ∀ μ ∈ stdSimplex ℝ Θ, V1 μ a ≤ JV ∧ yV ≤ V1 μ (Model.infTime f) ∧
      U1 μ a ≤ JU ∧ yU ≤ U1 μ (Model.infTime f))
    (hatom : f {p | p.2 = Model.infTime f} = 0) : False := by
  obtain ⟨⟨hfD, hOCC⟩, hopt⟩ := hf
  haveI := hfD.1
  obtain ⟨tl, htl⟩ : ∃ tl, Model.infTime f = tl := ⟨_, rfl⟩
  rw [htl] at ha1 hJ hatom
  obtain ⟨htlT, -, ⟨μ', hμ', hsupp⟩, hbefore⟩ := infTime_props M hM f hfD
  rw [htl] at htlT hsupp hbefore
  obtain ⟨htbT, -, -⟩ := supTime_props M hM f hfD
  have haT : a ∈ M.T := ⟨by linarith [htlT.1], by linarith [htbT.2]⟩
  -- nothing stops at or before `t̲`
  have hle_tl : f {p : (Θ → ℝ) × ℝ | p.2 ≤ tl} = 0 := by
    refine measure_mono_null (t := {p : (Θ → ℝ) × ℝ | p.2 < tl} ∪ {p | p.2 = tl})
      (fun p hp => ?_) (measure_union_null hbefore hatom)
    rcases lt_or_eq_of_le (show p.2 ≤ tl from hp) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hcb0 : contBelief f tl = M.μ0 := by
    funext θ; rw [contBelief, t4b_restrict_full f tl hle_tl]; exact hfD.2.2 θ
  -- constants
  obtain ⟨Kh, hKh0, hKh⟩ := uhom_bound M hM
  obtain ⟨CV, hCV⟩ := hM.V_bdd
  obtain ⟨CU, hCU⟩ := hM.U_bdd
  obtain ⟨K, hKdef⟩ : ∃ K, K = Kh + |CV| + |CU| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  have hKV : ∀ p ∈ M.D, |M.V p.1 p.2| ≤ K := fun p hp => by
    have := hCV p hp; have := le_abs_self CV; have := abs_nonneg CU; linarith
  have hKU : ∀ p ∈ M.D, |M.U p.1 p.2| ≤ K := fun p hp => by
    have := hCU p hp; have := le_abs_self CU; have := abs_nonneg CV; linarith
  have hKt : ∀ t ∈ M.T, ∀ x : Θ → ℝ, (∀ θ, 0 ≤ x θ) → |M.Uhom x t| ≤ K * ∑ θ, x θ := by
    intro t ht x hx
    have h1 := hKh x hx t ht
    have hs : 0 ≤ ∑ θ, x θ := Finset.sum_nonneg fun θ _ => hx θ
    have : Kh * ∑ θ, x θ ≤ K * ∑ θ, x θ := mul_le_mul_of_nonneg_right
      (by rw [hKdef]; linarith [abs_nonneg CV, abs_nonneg CU]) hs
    linarith
  obtain ⟨c0, hc0, hc0μ⟩ := t4b_c0 M hM
  -- time calculus
  have hccV := fun μ (hμ : μ ∈ stdSimplex ℝ Θ) => concave_calc M hM (M.V μ) (V1 μ) (V2 μ)
    (hV μ hμ) (fun t ht => (hcurv μ hμ t ht).1)
  have hccU := fun μ (hμ : μ ∈ stdSimplex ℝ Θ) => concave_calc M hM (M.U μ) (U1 μ) (U2 μ)
    (hU μ hμ) (fun t ht => (hcurv μ hμ t ht).2)
  obtain ⟨-, hJb, -, hJd⟩ := hJ μ' hμ'
  obtain ⟨κV, hκVdef⟩ : ∃ x, x = yV - JV := ⟨_, rfl⟩
  obtain ⟨κU, hκUdef⟩ : ∃ x, x = yU - JU := ⟨_, rfl⟩
  have hκV : 0 < κV := by rw [hκVdef]; linarith
  have hκU : 0 < κU := by rw [hκUdef]; linarith
  have hDt := t4b_dtail_pos M hM f hfD a ha2
  obtain ⟨Dt, hDtdef⟩ : ∃ x, (∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f) = x := ⟨_, rfl⟩
  rw [hDtdef] at hDt
  obtain ⟨t1, ht1a, ht1b, ht1c, ht1V, ht1U, ht1cb⟩ := t4b_choose_t1 M f hfD tl a htlT ha1 haT
    (V1 μ') (U1 μ') (hccV μ' hμ').1 (hccU μ' hμ').1 (yV - κV / 4) (yU - κU / 4)
    (by linarith) (by linarith) Dt hDt (c0 / 2) (by linarith) hcb0
  obtain ⟨s, hsdef⟩ : ∃ x, x = t1 - tl := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; linarith
  have ht1T : t1 ∈ M.T := ⟨by linarith [htlT.1], by linarith [haT.2]⟩
  have hq1V : M.V μ' tl + s * (yV - κV / 4) ≤ M.V μ' t1 := by
    have h1 := (hccV μ' hμ').2.2.2 tl htlT t1 ht1T ht1a.le
    have h2 : s * (yV - κV / 4) ≤ s * V1 μ' t1 := mul_le_mul_of_nonneg_left ht1V.le hs.le
    rw [← hsdef] at h1; linarith
  have hq1U : M.U μ' tl + s * (yU - κU / 4) ≤ M.U μ' t1 := by
    have h1 := (hccU μ' hμ').2.2.2 tl htlT t1 ht1T ht1a.le
    have h2 : s * (yU - κU / 4) ≤ s * U1 μ' t1 := mul_le_mul_of_nonneg_left ht1U.le hs.le
    rw [← hsdef] at h1; linarith
  have hlateV : ∀ p ∈ M.D, a < p.2 → -((p.2 - a) * JV) ≤ M.V p.1 a - M.V p.1 p.2 := by
    intro p hp hap
    have h1 := (hccV p.1 hp.1).2.2.1 a haT p.2 hp.2
    have h2 : (p.2 - a) * V1 p.1 a ≤ (p.2 - a) * JV :=
      mul_le_mul_of_nonneg_left (hJ p.1 hp.1).1 (by linarith)
    linarith
  have hlateU : ∀ p ∈ M.D, a < p.2 → -((p.2 - a) * JU) ≤ M.U p.1 a - M.U p.1 p.2 := by
    intro p hp hap
    have h1 := (hccU p.1 hp.1).2.2.1 a haT p.2 hp.2
    have h2 : (p.2 - a) * U1 p.1 a ≤ (p.2 - a) * JU :=
      mul_le_mul_of_nonneg_left (hJ p.1 hp.1).2.2.1 (by linarith)
    linarith
  -- the box
  obtain ⟨ηV, hηVdef⟩ : ∃ x, x = s * κV / 8 := ⟨_, rfl⟩
  obtain ⟨ηU, hηUdef⟩ : ∃ x, x = s * κU / 8 := ⟨_, rfl⟩
  have hηV : 0 < ηV := by rw [hηVdef]; positivity
  have hηU : 0 < ηU := by rw [hηUdef]; positivity
  obtain ⟨ε, hε, hεP⟩ := t4b_choose_eps M h2 (μ', tl) ⟨hμ', htlT⟩ ηV ηU hηV hηU
  obtain ⟨κm, hκmdef⟩ : ∃ x, x = min κV κU := ⟨_, rfl⟩
  have hκm : 0 < κm := by rw [hκmdef]; exact lt_min hκV hκU
  obtain ⟨r, hrdef⟩ : ∃ x, x = min (min ε s) (min (c0 / 4) (s * κm * c0 / (32 * (K + 1)))) :=
    ⟨_, rfl⟩
  have hr : 0 < r := by
    rw [hrdef]; exact lt_min (lt_min hε hs) (lt_min (by linarith) (by positivity))
  have hrε : r ≤ ε := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrs : r ≤ s := by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrc : r ≤ c0 / 4 := by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hrK : r ≤ s * κm * c0 / (32 * (K + 1)) := by
    rw [hrdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨B, hBdef⟩ : ∃ B : Set ((Θ → ℝ) × ℝ), B = Metric.ball (μ', tl) r := ⟨_, rfl⟩
  have hB : MeasurableSet B := by rw [hBdef]; exact measurableSet_ball
  have hBdist : ∀ p ∈ B, (∀ θ, |p.1 θ - μ' θ| ≤ r) ∧ |p.2 - tl| < r ∧ dist p (μ', tl) < r := by
    intro p hp
    rw [hBdef] at hp
    have hd : dist p (μ', tl) < r := Metric.mem_ball.1 hp
    have hd' := hd
    rw [Prod.dist_eq] at hd
    refine ⟨fun θ => ?_, ?_, hd'⟩
    · have := dist_le_pi_dist p.1 μ' θ
      rw [Real.dist_eq] at this
      exact le_trans this (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hd))
    · have := lt_of_le_of_lt (le_max_right _ _) hd
      rwa [Real.dist_eq] at this
  have hBa : B ⊆ {p | p.2 ≤ a} := by
    intro p hp
    have := (abs_lt.1 (hBdist p hp).2.1).2
    show p.2 ≤ a
    linarith
  have hBP : ∀ p ∈ B, p ∈ M.D → M.V p.1 p.2 < M.V μ' tl + ηV ∧ M.U p.1 p.2 < M.U μ' tl + ηU :=
    fun p hp hpD => hεP p (lt_of_lt_of_le (hBdist p hp).2.2 hrε) hpD
  obtain ⟨m, hmB⟩ : ∃ m, f.real B = m := ⟨_, rfl⟩
  have hmpos : 0 < m := by
    rw [← hmB]
    have := hsupp B (by rw [hBdef]; exact Metric.ball_mem_nhds _ hr)
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  have hm1 : m ≤ 1 := by
    rw [← hmB]
    calc f.real B ≤ f.real univ := measureReal_mono (subset_univ _)
      _ = 1 := probReal_univ
  have hm0 := hmpos.le
  have hface : ∀ θ, M.μ0 θ = 0 → μ' θ = 0 ∧ ∀ᵐ p ∂f, p.1 θ = 0 :=
    fun θ h0 => t4b_face M f hfD (μ', tl) hsupp hμ' θ h0
  obtain ⟨hd0, hdb, hdf⟩ := t4b_dfacts M f hfD B hB m hmB μ' hμ' r hr.le
    (fun p hp => (hBdist p hp).1) hface
  -- mixing
  obtain ⟨κ, hκdef⟩ : ∃ x, x = 2 * r * m / c0 := ⟨_, rfl⟩
  have hκpos : 0 < κ := by rw [hκdef]; positivity
  have hrm : r * m ≤ c0 / 4 := (mul_le_of_le_one_right hr.le hm1).trans hrc
  have hκ12 : κ ≤ 1 / 2 := by
    rw [hκdef, div_le_iff₀ hc0]
    linarith
  have hκ0 := hκpos.le
  have hκ1 : κ ≤ 1 := by linarith
  have hκ1' : κ < 1 := by linarith
  have hmh := t4b_mh M.μ0 (fun θ => m * μ' θ - ∫ p in B, p.1 θ ∂f) hM.prior_mem c0 κ r m hc0
    hκdef hκpos hκ1 hd0 hdb hdf hc0μ
  obtain ⟨mh, hmhdef⟩ : ∃ mh : Θ → ℝ,
      mh = fun θ => M.μ0 θ - (1 - κ) / κ * (m * μ' θ - ∫ p in B, p.1 θ ∂f) := ⟨_, rfl⟩
  rw [← hmhdef] at hmh
  have hq1 : ((μ', t1) : (Θ → ℝ) × ℝ) ∈ M.D := ⟨hμ', ht1T⟩
  have hq2 : ((mh, tl) : (Θ → ℝ) × ℝ) ∈ M.D := ⟨hmh, htlT⟩
  -- truncation weight
  obtain ⟨ρ, hρdef⟩ : ∃ x, x = m * s / Dt := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρdef, div_le_one hDt]
    have : s < Dt := by rw [hsdef]; linarith
    have := mul_le_of_le_one_left hs.le hm1
    linarith
  have hρD : ρ * (∫ p in {p : (Θ → ℝ) × ℝ | a < p.2}, (p.2 - a) ∂f) = m * s := by
    rw [hDtdef, hρdef]; field_simp
  have hq1a : ((μ', t1) : (Θ → ℝ) × ℝ).2 ≤ a := ht1b.le
  -- the competitor
  have hgP := t4b_prob M f hfD B hB m hm0 hmB (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0
    hκ1 hBa hq1a
  have hgDc := t4b_D M f hfD B m (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT
  have hmean : ∀ θ, ∫ p, p.1 θ ∂(t4bG f B m (μ', t1) (mh, tl) a ρ κ) = M.μ0 θ := by
    intro θ
    have h := t4b_integral M f hfD B hB m hm0 (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0
      hκ1 hBa hq1a (fun p => p.1 θ) (reg_meas_coord θ) 1 (fun p hp => by
        have := mem_Icc_of_mem_stdSimplex hp.1 θ
        rw [abs_le]; constructor <;> linarith [this.1, this.2])
    simp only [setTime, sub_self, integral_zero, mul_zero, add_zero] at h
    rw [h, hfD.2.2 θ, hmhdef]
    field_simp
    ring
  have hgIn : M.InDeltaMu0 (t4bG f B m (μ', t1) (mh, tl) a ρ κ) := ⟨hgP, hgDc, hmean⟩
  -- bookkeeping for the mixing cost
  have hκK : ∀ κw, κm ≤ κw → 2 * K * κ ≤ m * s * κw / 8 := by
    intro κw hκw
    have hrK' : r * (32 * (K + 1)) ≤ s * κm * c0 := (le_div_iff₀ (by positivity)).1 hrK
    have h1 : 32 * K * r ≤ s * κw * c0 := by
      have : s * κm * c0 ≤ s * κw * c0 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκw hs.le) hc0.le
      linarith [hr.le]
    have h2 := mul_le_mul_of_nonneg_left h1 hm0
    rw [hκdef, show 2 * K * (2 * r * m / c0) = (4 * K * r * m) / c0 by ring, div_le_iff₀ hc0]
    linarith
  have hκKV := hκK κV (by rw [hκmdef]; exact min_le_left _ _)
  have hκKU := hκK κU (by rw [hκmdef]; exact min_le_right _ _)
  -- obedience of the competitor
  have hgOCC : M.OCC (t4bG f B m (μ', t1) (mh, tl) a ρ κ) := by
    intro t ht
    have htT : t ∈ M.T := ⟨ht.1, ht.2.le⟩
    have hsf := hOCC t ht
    rcases lt_or_ge t tl with h1 | h1
    · -- before `t̲`: everything continues
      have hfnull : f {p : (Θ → ℝ) × ℝ | p.2 ≤ t} = 0 :=
        measure_mono_null (fun p (hp : p.2 ≤ t) => (show p.2 < tl from lt_of_le_of_lt hp h1))
          hbefore
      have hgnull := t4b_null M f hfD B hB m hm0 hmB (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1
        hκ0 hκ1 hBa hq1a t hfnull (show t < t1 by linarith) (show t < tl from h1) (by linarith)
      have hcbg : contBelief (t4bG f B m (μ', t1) (mh, tl) a ρ κ) t = contBelief f t := by
        funext θ
        rw [contBelief, contBelief, t4b_restrict_full _ t hgnull, t4b_restrict_full _ t hfnull,
          hmean θ, hfD.2.2 θ]
      have e1 : M.contValue (t4bG f B m (μ', t1) (mh, tl) a ρ κ) t =
          ∫ p, M.U p.1 p.2 ∂(t4bG f B m (μ', t1) (mh, tl) a ρ κ) :=
        t4b_restrict_full _ t hgnull _
      have e2 : M.contValue f t = ∫ p, M.U p.1 p.2 ∂f := t4b_restrict_full _ t hfnull _
      have hUi := t4b_integral M f hfD B hB m hm0 (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1
        hκ0 hκ1 hBa hq1a (fun p => M.U p.1 p.2) hM.U_meas K hKU
      have hgain := t4b_gain M f hfD B hB (fun p => M.U p.1 p.2) hM.U_meas K hKU a haT
        (μ', t1) (mh, tl) hq2 JU yU κU ηU s m ρ κ (M.U μ' tl) hmB
        (fun p hp hpD => (hBP p hp hpD).2.le) hq1U hlateU hκUdef hκU (by rw [hηUdef]) hs hmpos
        hρD hρ0 hκ0 hκ12 hκKU
      have hsf' : 0 ≤ M.contValue f t - M.Uhom (contBelief f t) t := hsf
      show 0 ≤ M.contValue _ t - M.Uhom (contBelief _ t) t
      rw [e1, hcbg, hUi]
      rw [e2] at hsf'
      linarith
    rcases lt_or_ge t t1 with h3 | h3
    · -- `t ∈ [t̲, t̲+s)`
      have hx : ∀ θ, M.μ0 θ ≠ 0 → c0 / 2 ≤ contBelief f t θ := by
        intro θ hθ
        have h4 := t4b_cb_anti M f hfD t t1 h3.le θ
        have h5 := ht1cb θ
        have h6 := hc0μ θ hθ
        linarith
      have hKr : 2 * K * (r * m) / (c0 / 2) ≤ m * s * κU / 8 := by
        have : 2 * K * (r * m) / (c0 / 2) = 2 * K * κ := by
          rw [hκdef]; field_simp
        rw [this]; exact hκKU
      exact t4b_occ_ii M hM f hfD B hB m hm0 (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1
        hBa hq1a t h1 hgIn hκ1' htT h3 (by linarith) tl htlT h1 K hK0 (hKt t htT) c0 r hc0 hr.le
        hrm hx hface (fun p hp => (hBdist p hp).1) hmB (M.U μ' tl) ηU s yU JU κU rfl
        (fun p hp hpD => (hBP p hp hpD).2.le) hq1U hlateU hκUdef hκU hηU.le (by rw [hηUdef]) hs
        hρD hKr hsf
    rcases lt_or_ge t a with h4 | h4
    · -- `t ∈ [t̲+s, a)`
      have hBt : B ⊆ {p | p.2 ≤ t} := by
        intro p hp
        have := (abs_lt.1 (hBdist p hp).2.1).2
        show p.2 ≤ t
        linarith
      exact t4b_occ_iii M hM f hfD B hB m hm0 (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0
        hκ1 hBa hq1a t (show tl ≤ t from h1) hgIn hκ1' h3 hBt h4
        (fun p hp hap => hM.U_antitone p.1 hp.1 haT hp.2 hap.le) hsf
    · -- `t ≥ a`
      exact t4b_occ_iv M hM f hfD B hB m hm0 (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1 hκ0 hκ1
        hBa hq1a t (show tl ≤ t from h1) hgIn hκ1' htT h4 hsf
  -- value comparison
  have hVi := t4b_integral M f hfD B hB m hm0 (μ', t1) (mh, tl) hq1 hq2 a ρ κ haT hρ0 hρ1
    hκ0 hκ1 hBa hq1a (fun p => M.V p.1 p.2) hM.V_meas K hKV
  have hgain := t4b_gain M f hfD B hB (fun p => M.V p.1 p.2) hM.V_meas K hKV a haT
    (μ', t1) (mh, tl) hq2 JV yV κV ηV s m ρ κ (M.V μ' tl) hmB
    (fun p hp hpD => (hBP p hp hpD).1.le) hq1V hlateV hκVdef hκV (by rw [hηVdef]) hs hmpos
    hρD hρ0 hκ0 hκ12 hκKV
  have hle := hopt _ ⟨hgIn, hgOCC⟩
  rw [hVi] at hle
  linarith

end PersuasionStopping.T4


open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T4
open Model PersuasionStopping.T3

theorem theorem_4_primal {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f) :
    Model.supTime f ≤ max (M.JsupInv V1 (Model.Jinf V1 (Model.infTime f)))
      (M.JsupInv U1 (Model.Jinf U1 (Model.infTime f))) := by
  by_contra hcon
  push Not at hcon
  set B := max (M.JsupInv V1 (Model.Jinf V1 (Model.infTime f)))
      (M.JsupInv U1 (Model.Jinf U1 (Model.infTime f))) with hB
  obtain ⟨htlT, -, -, -⟩ := infTime_props M hM f hf.1.1
  obtain ⟨hsupT, -, -⟩ := supTime_props M hM f hf.1.1
  have hle : Model.infTime f ≤ B :=
    (le_jsupInv M hM V1 (Model.infTime f) htlT).trans (le_max_left _ _)
  set a := (B + Model.supTime f) / 2 with ha
  have hBa : B < a := by rw [ha]; linarith
  have has : a < Model.supTime f := by rw [ha]; linarith
  have haT : a ∈ M.T := ⟨by linarith [htlT.1], by linarith [hsupT.2]⟩
  obtain ⟨hta, JV, yV, JU, yU, hV', hU', hJ⟩ :=
    jbound M hM V1 U1 (Model.infTime f) a htlT haT hBa
  by_cases hatom : f {p | p.2 = Model.infTime f} = 0
  · exact case_noatom_proof M hM h2 U1 U2 V1 V2 hU hV hcurv f hf a hta has JV yV JU yU hV' hU' hJ hatom
  · exact case_atom_proof M hM h2 U1 U2 V1 V2 hU hV hcurv f hf a hta has JV yV JU yU hV' hU' hJ
      (pos_iff_ne_zero.2 hatom)

end PersuasionStopping.T4

open MeasureTheory Set Filter Topology Real in
open scoped ENNReal in
open PersuasionStopping in
theorem solution {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, V2 μ t < 0 ∧ U2 μ t < 0)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f) :
    Model.supTime f ≤ max (M.JsupInv V1 (Model.Jinf V1 (Model.infTime f)))
      (M.JsupInv U1 (Model.Jinf U1 (Model.infTime f))) :=
  PersuasionStopping.T4.theorem_4_primal M hM h2 U1 U2 V1 V2 hU hV hcurv f hf
