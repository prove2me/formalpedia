-- Prove2me | solution 1 for RobustRegulation.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:21.422362+00:00
-- url     : https://prove2.me/submissions/646d5170-edbf-49e0-9289-a7181efa88a1

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

-- ===== Env =====
namespace RobustRegulation

namespace TypeEnvironment

variable (E : TypeEnvironment)

lemma Θ_eq : E.Θ = Set.Icc E.lower E.upper := rfl

lemma measurableSet_Θ : MeasurableSet E.Θ := measurableSet_Icc

lemma isCompact_Θ : IsCompact E.Θ := isCompact_Icc

lemma isClosed_Θ : IsClosed E.Θ := isClosed_Icc

lemma convex_Θ : Convex ℝ E.Θ := convex_Icc _ _

instance isProb : IsProbabilityMeasure E.F := E.probability

lemma lower_mem : E.lower ∈ E.Θ := ⟨le_rfl, fun i => (E.nondegenerate i).le⟩

lemma upper_mem : E.upper ∈ E.Θ := ⟨fun i => (E.nondegenerate i).le, le_rfl⟩

lemma F_compl : E.F E.Θᶜ = 0 := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF, withDensity_apply_eq_zero' (hfm.ennreal_ofReal.aemeasurable)]
  convert measure_empty (μ := (volume : Measure (TypeVector E.d)))
  ext x
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
  intro h hx
  exact h (by rw [hfout x hx]; simp)

lemma ae_mem : ∀ᵐ θ ∂E.F, θ ∈ E.Θ := by
  rw [ae_iff]; exact E.F_compl

lemma restrict_Θ : E.F.restrict E.Θ = E.F := Measure.restrict_eq_self_of_ae_mem E.ae_mem

lemma F_ac : E.F ≪ volume := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF]; exact withDensity_absolutelyContinuous _ _

lemma vol_null_of_F_null (S : Set (TypeVector E.d)) (h : E.F S = 0) :
    volume (E.Θ ∩ S) = 0 := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF, withDensity_apply_eq_zero' (hfm.ennreal_ofReal.aemeasurable)] at h
  refine measure_mono_null ?_ h
  intro x ⟨hx, hS⟩
  refine ⟨?_, hS⟩
  simp only [mem_setOf_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact hfpos x hx

lemma face_null (i : Fin E.d) (a : ℝ) : E.F {θ | θ i = a} = 0 := by
  apply E.F_ac
  classical
  have hsub : {θ : TypeVector E.d | θ i = a} ⊆
      Set.univ.pi (fun j => if j = i then ({a} : Set ℝ) else Set.univ) := by
    intro θ hθ j _
    by_cases hj : j = i
    · subst hj; simpa using hθ
    · simp [hj]
  refine measure_mono_null hsub ?_
  rw [volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

end TypeEnvironment

/-! ## Basic integrability helpers -/

lemma TypeEnvironment.integrable_of_bdd (E : TypeEnvironment) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    Integrable φ E.F :=
  Integrable.of_bound hφ K (E.ae_mem.mono fun θ hθ => by simpa using hK θ hθ)

lemma TypeEnvironment.integrable_mean_mul (E : TypeEnvironment) {μ : ℝ} {m : ConditionalMean E}
    (hm : InMZero E μ m) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    Integrable (fun θ => (m θ : ℝ) * φ θ) E.F :=
  hm.2.1.mul_bdd hφ (E.ae_mem.mono fun θ hθ => by simpa using hK θ hθ)

/-- Covariance with a test function splits as `∫ m φ - μ ∫ φ`. -/
lemma TypeEnvironment.cov_eq (E : TypeEnvironment) {μ : ℝ} {m : ConditionalMean E}
    (hm : InMZero E μ m) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    SelectionCovariance E μ m φ = ∫ θ, (m θ : ℝ) * φ θ ∂E.F - μ * ∫ θ, φ θ ∂E.F := by
  unfold SelectionCovariance
  simp_rw [sub_mul]
  rw [integral_sub (E.integrable_mean_mul hm hφ K hK) ((E.integrable_of_bdd hφ K hK).const_mul μ),
    integral_const_mul]

/-! ## Contraction maps toward a point of the rectangle -/

def contr {d : ℕ} (a : TypeVector d) (l : ℝ) (y : TypeVector d) : TypeVector d :=
  a + l • (y - a)

lemma contr_continuous {d : ℕ} (a : TypeVector d) (l : ℝ) : Continuous (contr a l) := by
  unfold contr; fun_prop

lemma contr_measurable {d : ℕ} (a : TypeVector d) (l : ℝ) : Measurable (contr a l) :=
  (contr_continuous a l).measurable

lemma contr_mem (E : TypeEnvironment) {a : TypeVector E.d} (ha : a ∈ E.Θ) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {y : TypeVector E.d} (hy : y ∈ E.Θ) :
    contr a l y ∈ E.Θ := by
  have : contr a l y = (1 - l) • a + l • y := by
    unfold contr; module
  rw [this]
  exact E.convex_Θ ha hy (by linarith) hl0 (by ring)

end RobustRegulation

-- ===== Model =====
namespace RobustRegulation

/-! ## Strictly concave functions: strict decrease away from a maximizer -/

lemma strictConcave_lt_right {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConcaveOn ℝ I f)
    {x0 k q : ℝ} (hx0 : x0 ∈ I) (hq : q ∈ I) (hmax : ∀ y ∈ I, f y ≤ f x0)
    (h1 : x0 ≤ k) (h2 : k < q) : f q < f k := by
  have hxq : x0 ≠ q := by intro h; subst h; linarith
  have hfq : f q ≤ f x0 := hmax q hq
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    have hmid : (x0 + q) / 2 ∈ openSegment ℝ x0 q := by
      rw [openSegment_eq_Ioo (by linarith)]; constructor <;> linarith
    have := hf.lt_on_openSegment hx0 hq hxq hmid
    rw [min_eq_right hfq] at this
    have hmI : (x0 + q) / 2 ∈ I := hf.1.openSegment_subset hx0 hq hmid
    linarith [hmax _ hmI]
  · have hk : k ∈ openSegment ℝ x0 q := by
      rw [openSegment_eq_Ioo (by linarith)]; exact ⟨h, h2⟩
    have := hf.lt_on_openSegment hx0 hq hxq hk
    rwa [min_eq_right hfq] at this

lemma strictConcave_lt_left {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConcaveOn ℝ I f)
    {x0 k q : ℝ} (hx0 : x0 ∈ I) (hq : q ∈ I) (hmax : ∀ y ∈ I, f y ≤ f x0)
    (h1 : k ≤ x0) (h2 : q < k) : f q < f k := by
  have hxq : q ≠ x0 := by intro h; subst h; linarith
  have hfq : f q ≤ f x0 := hmax q hq
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    have hmid : (q + k) / 2 ∈ openSegment ℝ q k := by
      rw [openSegment_eq_Ioo (by linarith)]; constructor <;> linarith
    have := hf.lt_on_openSegment hq hx0 hxq hmid
    rw [min_eq_left hfq] at this
    have hmI : (q + k) / 2 ∈ I := hf.1.openSegment_subset hq hx0 hmid
    linarith [hmax _ hmI]
  · have hk : k ∈ openSegment ℝ q x0 := by
      rw [openSegment_eq_Ioo (by linarith)]; exact ⟨h2, h⟩
    have := hf.lt_on_openSegment hq hx0 hxq hk
    rwa [min_eq_left hfq] at this

namespace MainModel

variable (M : MainModel)

/-- Net utility `u(q,θ) - p q` at the linear price `p`. -/
def net (p q : ℝ) (θ : TypeVector M.env.d) : ℝ := M.u q θ - p * q

lemma net_strictConcave (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) :
    StrictConcaveOn ℝ (Icc 0 M.A) (fun q => M.net p q θ) := by
  have hcd := M.quantity_twice_contDiff θ hθ
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 M.A)
  · exact hcd.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  · intro x hx
    rw [interior_Icc] at hx
    have hev : deriv (fun q => M.net p q θ) =ᶠ[𝓝 x]
        fun y => deriv (fun q => M.u q θ) y - p := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hd : DifferentiableAt ℝ (fun q => M.u q θ) y :=
        (hcd.contDiffAt (Icc_mem_nhds hy.1 hy.2)).differentiableAt (by norm_num)
      have hd2 : HasDerivAt (fun q => M.net p q θ) (deriv (fun q => M.u q θ) y - p * 1) y :=
        hd.hasDerivAt.sub ((hasDerivAt_id y).const_mul p)
      rw [hd2.deriv, mul_one]
    show deriv (deriv (fun q => M.net p q θ)) x < 0
    rw [hev.deriv_eq, deriv_sub_const]
    exact M.second_derivative_neg x hx θ hθ

lemma demand_mem (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) :
    M.demand p θ ∈ Icc 0 M.A := M.demand_feasible p θ hθ

lemma net_le_demand (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {q : ℝ}
    (hq : q ∈ Icc 0 M.A) : M.net p q θ ≤ M.net p (M.demand p θ) θ :=
  M.demand_optimal p θ hθ q hq

lemma net_lt_demand (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {q : ℝ}
    (hq : q ∈ Icc 0 M.A) (hne : q ≠ M.demand p θ) :
    M.net p q θ < M.net p (M.demand p θ) θ := by
  refine lt_of_le_of_ne (M.net_le_demand p hθ hq) fun heq => hne ?_
  apply M.demand_unique p θ hθ q hq
  intro r hr
  have := M.net_le_demand p hθ hr
  unfold net at this heq
  linarith

/-- Strict optimality of `max (D p θ) k` on `[k, A]`. -/
lemma net_lt_floor (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc k M.A) (hne : q ≠ max (M.demand p θ) k) :
    M.net p q θ < M.net p (max (M.demand p θ) k) θ := by
  have hD := M.demand_mem p hθ
  have hqI : q ∈ Icc 0 M.A := ⟨hk.1.trans hq.1, hq.2⟩
  rcases le_total k (M.demand p θ) with h | h
  · rw [max_eq_left h] at hne ⊢
    exact M.net_lt_demand p hθ hqI hne
  · rw [max_eq_right h] at hne ⊢
    have hlt : k < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
    exact strictConcave_lt_right (f := fun q => M.net p q θ) (M.net_strictConcave p hθ) hD hqI
      (fun y hy => M.net_le_demand p hθ hy) h hlt

lemma net_le_floor (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc k M.A) :
    M.net p q θ ≤ M.net p (max (M.demand p θ) k) θ := by
  by_cases hne : q = max (M.demand p θ) k
  · rw [hne]
  · exact (M.net_lt_floor p hθ hk hq hne).le

/-- Strict optimality of `min (D p θ) k` on `[0, k]`. -/
lemma net_lt_ceiling (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc 0 k) (hne : q ≠ min (M.demand p θ) k) :
    M.net p q θ < M.net p (min (M.demand p θ) k) θ := by
  have hD := M.demand_mem p hθ
  have hqI : q ∈ Icc 0 M.A := ⟨hq.1, hq.2.trans hk.2⟩
  rcases le_total (M.demand p θ) k with h | h
  · rw [min_eq_left h] at hne ⊢
    exact M.net_lt_demand p hθ hqI hne
  · rw [min_eq_right h] at hne ⊢
    have hlt : q < k := lt_of_le_of_ne hq.2 hne
    exact strictConcave_lt_left (f := fun q => M.net p q θ) (M.net_strictConcave p hθ) hD hqI
      (fun y hy => M.net_le_demand p hθ hy) h hlt

lemma net_le_ceiling (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc 0 k) :
    M.net p q θ ≤ M.net p (min (M.demand p θ) k) θ := by
  by_cases hne : q = min (M.demand p θ) k
  · rw [hne]
  · exact (M.net_lt_ceiling p hθ hk hq hne).le

/-! ## Monotonicity (Topkis) -/

lemma ic_monotoneOn {q : FullAllocation M} {t : FullPayment M}
    (hIC : IncentiveCompatible M q t) (ξ : NNReal) :
    MonotoneOn (fun θ => q θ ξ) M.env.Θ := by
  intro θL hL θH hH hle
  by_contra hlt
  push_neg at hlt
  have hne : θL ≠ θH := by rintro rfl; exact lt_irrefl _ hlt
  have hfL := hIC.1 θL hL ξ
  have hfH := hIC.1 θH hH ξ
  have hid := M.strict_increasing_differences (q θH ξ) (q θL ξ) hfH.1 hlt hfL.2
    θL hL θH hH hle hne
  have h1 := hIC.2 θL hL ξ θH hH ξ
  have h2 := hIC.2 θH hH ξ θL hL ξ
  linarith

end MainModel

end RobustRegulation

-- ===== Lemma1 =====
namespace RobustRegulation

namespace MainModel

variable (M : MainModel)

/-- Under (IC), quantities are ordered across strictly comparable types, whatever the
externality reports. -/
lemma ic_cross_le {q : FullAllocation M} {t : FullPayment M} (hIC : IncentiveCompatible M q t)
    {θL θH : TypeVector M.env.d} (hL : θL ∈ M.env.Θ) (hH : θH ∈ M.env.Θ) (hle : θL ≤ θH)
    (hne : θL ≠ θH) (ξL ξH : NNReal) : q θL ξL ≤ q θH ξH := by
  by_contra hlt
  push_neg at hlt
  have hfL := hIC.1 θL hL ξL
  have hfH := hIC.1 θH hH ξH
  have hid := M.strict_increasing_differences (q θH ξH) (q θL ξL) hfH.1 hlt hfL.2
    θL hL θH hH hle hne
  have h1 := hIC.2 θL hL ξL θH hH ξH
  have h2 := hIC.2 θH hH ξH θL hL ξL
  linarith

end MainModel

/-- Kang (2026), Lemma 1. -/
theorem lemma_1_proof (M : MainModel) (q : FullAllocation M) (hq : Implementable M q) :
    ∃ qhat : ReducedAllocation M,
      (∀ θ ∈ M.env.Θ, QuantityFeasible M (qhat θ)) ∧
      M.env.Nondecreasing qhat ∧
      ∀ᵐ θ ∂M.env.F, θ ∈ M.env.Θ → ∀ ξ, q θ ξ = qhat θ := by
  obtain ⟨t, hIC⟩ := hq
  set E := M.env
  set qhat : ReducedAllocation M := fun θ => q θ 0 with hqhat
  have hmono : MonotoneOn qhat E.Θ := M.ic_monotoneOn hIC 0
  refine ⟨qhat, fun θ hθ => hIC.1 θ hθ 0, hmono, ?_⟩
  -- upper and lower sets generated by the level sets of `qhat`
  set U : ℚ → Set (TypeVector E.d) :=
    fun a => {x | ∃ θ ∈ E.Θ, (a : ℝ) < qhat θ ∧ θ ≤ x} with hU
  set L : ℚ → Set (TypeVector E.d) :=
    fun a => {x | ∃ θ ∈ E.Θ, qhat θ < (a : ℝ) ∧ x ≤ θ} with hL
  have hUup : ∀ a, IsUpperSet (U a) := fun a x y hxy ⟨θ, hθ, h1, h2⟩ => ⟨θ, hθ, h1, h2.trans hxy⟩
  have hLlo : ∀ a, IsLowerSet (L a) := fun a x y hxy ⟨θ, hθ, h1, h2⟩ => ⟨θ, hθ, h1, hxy.trans h2⟩
  set N : Set (TypeVector E.d) := (⋃ i, {θ : TypeVector E.d | θ i = E.lower i}) ∪
    (⋃ i, {θ : TypeVector E.d | θ i = E.upper i}) ∪
    ⋃ a : ℚ, (frontier (U a) ∪ frontier (L a)) with hN
  have hN0 : E.F N = 0 := by
    refine measure_union_null (measure_union_null ?_ ?_) ?_
    · exact measure_iUnion_null fun i => E.face_null i _
    · exact measure_iUnion_null fun i => E.face_null i _
    · refine measure_iUnion_null fun a => E.F_ac ?_
      exact measure_union_null (hUup a).null_frontier (hLlo a).null_frontier
  rw [ae_iff]
  refine measure_mono_null ?_ hN0
  intro θ hθ
  simp only [mem_setOf_eq, Classical.not_imp, not_forall] at hθ
  obtain ⟨hθΘ, ξ, hξ⟩ := hθ
  by_contra hθN
  simp only [hN, mem_union, mem_iUnion, mem_setOf_eq, not_or, not_exists] at hθN
  obtain ⟨⟨hlo, hup⟩, hfr⟩ := hθN
  have hlt_up : ∀ i, θ i < E.upper i := fun i => lt_of_le_of_ne (hθΘ.2 i) (hup i)
  have hlt_lo : ∀ i, E.lower i < θ i := fun i => lt_of_le_of_ne (hθΘ.1 i) (Ne.symm (hlo i))
  have hd : Nonempty (Fin E.d) := ⟨⟨0, E.positive_dimension⟩⟩
  -- perturbations along the diagonal
  have htend : ∀ s : ℝ, Tendsto (fun ε : ℝ => θ + (s * ε) • (1 : TypeVector E.d))
      (𝓝[>] 0) (𝓝 θ) := by
    intro s
    have : Tendsto (fun ε : ℝ => θ + (s * ε) • (1 : TypeVector E.d)) (𝓝 0)
        (𝓝 (θ + (s * 0) • (1 : TypeVector E.d))) :=
      ((continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev_up : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ + (1 * ε) • (1 : TypeVector E.d) ∈ E.Θ := by
    have hopen : IsOpen {x : TypeVector E.d | ∀ i, x i < E.upper i} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i) continuous_const
    filter_upwards [(htend 1).eventually (hopen.mem_nhds hlt_up), self_mem_nhdsWithin]
      with ε h1 h2
    refine ⟨fun i => ?_, fun i => (h1 i).le⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    have := hθΘ.1 i; have : (0 : ℝ) < ε := h2; nlinarith
  have hev_lo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), θ + (-1 * ε) • (1 : TypeVector E.d) ∈ E.Θ := by
    have hopen : IsOpen {x : TypeVector E.d | ∀ i, E.lower i < x i} := by
      simp only [setOf_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
    filter_upwards [(htend (-1)).eventually (hopen.mem_nhds hlt_lo), self_mem_nhdsWithin]
      with ε h1 h2
    refine ⟨fun i => (h1 i).le, fun i => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    have := hθΘ.2 i; have : (0 : ℝ) < ε := h2; nlinarith
  have hne_of_pos : ∀ (s ε : ℝ), s ≠ 0 → 0 < ε → θ + (s * ε) • (1 : TypeVector E.d) ≠ θ := by
    intro s ε hs hε h
    have := congrFun h ⟨0, E.positive_dimension⟩
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      add_eq_left] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hs h
    · exact hε.ne' h
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · -- `q θ ξ < qhat θ`: `θ` lies on the frontier of a lower set
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hlt
    apply (hfr a).2
    refine ⟨?_, fun hint => ?_⟩
    · apply mem_closure_of_tendsto (htend (-1))
      filter_upwards [hev_lo, self_mem_nhdsWithin] with ε hε hεpos
      refine ⟨_, hε, ?_, le_rfl⟩
      have hle : θ + (-1 * ε) • (1 : TypeVector E.d) ≤ θ := by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        have : (0 : ℝ) < ε := hεpos; linarith
      have := M.ic_cross_le hIC hε hθΘ hle (hne_of_pos (-1) ε (by norm_num) hεpos) 0 ξ
      exact lt_of_le_of_lt this ha1
    · obtain ⟨θ0, hθ0, h1, h2⟩ := interior_subset hint
      have := hmono hθΘ hθ0 h2
      linarith
  · -- `qhat θ < q θ ξ`: `θ` lies on the frontier of an upper set
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hgt
    apply (hfr a).1
    refine ⟨?_, fun hint => ?_⟩
    · apply mem_closure_of_tendsto (htend 1)
      filter_upwards [hev_up, self_mem_nhdsWithin] with ε hε hεpos
      refine ⟨_, hε, ?_, le_rfl⟩
      have hle : θ ≤ θ + (1 * ε) • (1 : TypeVector E.d) := by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
        have : (0 : ℝ) < ε := hεpos; linarith
      have := M.ic_cross_le hIC hθΘ hε hle (Ne.symm (hne_of_pos 1 ε (by norm_num) hεpos)) ξ 0
      exact lt_of_lt_of_le ha2 this
    · obtain ⟨θ0, hθ0, h1, h2⟩ := interior_subset hint
      have := hmono hθ0 hθΘ h2
      linarith

end RobustRegulation

open RobustRegulation in
theorem solution (M : MainModel) (q : FullAllocation M) (hq : Implementable M q) :
    ∃ qhat : ReducedAllocation M,
      (∀ θ ∈ M.env.Θ, QuantityFeasible M (qhat θ)) ∧
      M.env.Nondecreasing qhat ∧
      ∀ᵐ θ ∂M.env.F, θ ∈ M.env.Θ → ∀ ξ, q θ ξ = qhat θ :=
  lemma_1_proof M q hq
