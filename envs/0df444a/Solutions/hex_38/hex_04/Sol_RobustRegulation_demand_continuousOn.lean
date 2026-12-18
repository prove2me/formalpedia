-- Prove2me | solution 1 for RobustRegulation.demand_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:45:26.184729+00:00
-- url     : https://prove2.me/submissions/7ffc3c44-bc72-4ead-b857-b06cf2a7cc3d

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

-- ===== Demand =====
namespace RobustRegulation

namespace MainModel

variable (M : MainModel)

lemma demand_monotoneOn_proof (p : ℝ) : MonotoneOn (M.demand p) M.env.Θ := by
  intro θL hL θH hH hle
  by_contra hlt
  push_neg at hlt
  have hne : θL ≠ θH := by rintro rfl; exact lt_irrefl _ hlt
  have hDL := M.demand_mem p hL
  have hDH := M.demand_mem p hH
  have hid := M.strict_increasing_differences (M.demand p θH) (M.demand p θL) hDH.1 hlt hDL.2
    θL hL θH hH hle hne
  have h1 := M.net_le_demand p hL hDH
  have h2 := M.net_le_demand p hH hDL
  unfold net at h1 h2
  linarith

/-! ## Continuity of demand (Berge) -/

lemma demand_continuousOn_proof (p : ℝ) : ContinuousOn (M.demand p) M.env.Θ := by
  intro θ0 hθ0
  apply (isCompact_Icc : IsCompact (Icc (0 : ℝ) M.A)).tendsto_nhds_of_unique_mapClusterPt
  · filter_upwards [self_mem_nhdsWithin] with θ hθ using M.demand_feasible p θ hθ
  · intro x hx hcl
    apply M.demand_unique p θ0 hθ0 x hx
    intro r hr
    by_contra hcon
    push_neg at hcon
    set δ := (M.net p r θ0 - M.net p x θ0) / 3 with hδ
    have hδpos : 0 < δ := by rw [hδ]; unfold net; linarith
    have hg : ContinuousOn (fun z : ℝ × TypeVector M.env.d => M.u z.1 z.2 - p * z.1)
        (Icc 0 M.A ×ˢ M.env.Θ) :=
      M.joint_continuous.sub (continuousOn_const.mul continuous_fst.continuousOn)
    have hgr : ContinuousWithinAt (fun θ => M.u r θ - p * r) M.env.Θ θ0 := by
      have : ContinuousOn (fun θ => M.u r θ - p * r) M.env.Θ := by
        refine ContinuousOn.sub ?_ continuousOn_const
        exact M.joint_continuous.comp (f := fun θ => (r, θ))
          (continuous_const.prodMk continuous_id).continuousOn (fun θ hθ => ⟨hr, hθ⟩)
      exact this θ0 hθ0
    have e1 : ∀ᶠ z in 𝓝[Icc 0 M.A ×ˢ M.env.Θ] (x, θ0),
        M.u z.1 z.2 - p * z.1 < M.u x θ0 - p * x + δ :=
      hg (x, θ0) ⟨hx, hθ0⟩ (Iio_mem_nhds (show M.u x θ0 - p * x <
        M.u x θ0 - p * x + δ by linarith))
    rw [nhdsWithin_prod_eq, Filter.eventually_prod_iff] at e1
    obtain ⟨Pa, hPa, Pb, hPb, hP⟩ := e1
    have e2 : ∀ᶠ θ in 𝓝[M.env.Θ] θ0, M.u r θ0 - p * r - δ < M.u r θ - p * r :=
      hgr (Ioi_mem_nhds (show M.u r θ0 - p * r - δ < M.u r θ0 - p * r by linarith))
    rw [mapClusterPt_iff_frequently] at hcl
    have hPa' : {y : ℝ | y ∈ Icc 0 M.A → Pa y} ∈ 𝓝 x := by
      exact mem_nhdsWithin_iff_eventually.mp hPa
    have hfr := hcl _ hPa'
    obtain ⟨θ, hθa, hθb, hθ2, hθΘ⟩ :=
      (hfr.and_eventually (hPb.and (e2.and self_mem_nhdsWithin))).exists
    have hDm := M.demand_mem p hθΘ
    have h1 := hP (hθa hDm) hθb
    simp only [mem_Iio] at h1
    have h3 := M.net_le_demand p hθΘ hr
    unfold net at h3 hδ
    linarith

end MainModel

end RobustRegulation

open RobustRegulation in
theorem solution (M : MainModel) (p : ℝ) : ContinuousOn (M.demand p) M.env.Θ :=
  M.demand_continuousOn_proof p
