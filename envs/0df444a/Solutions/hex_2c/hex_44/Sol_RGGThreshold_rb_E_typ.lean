-- Prove2me | solution 1 for RGGThreshold.rb_E_typ
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:32:17.393686+00:00
-- url     : https://prove2.me/submissions/5f1b37e6-06c7-4de9-8868-ed83d95a7205

import Mathlib
import Definitions.hex_02.hex_ce.Def_RGGDetect_unifSphere
import Theorems.hex_c9.hex_1b.Thm_GaussianPerimeter_uniformSphere_cap_le_capTail
import Theorems.hex_a0.hex_f1.Thm_GaussianPerimeter_capTail_le
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory Set
open scoped Pointwise

namespace RGGThreshold.RBD

theorem unifSphere_isom (d : ℕ) (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    RGGDetect.unifSphere d {x | e (x : EuclideanSpace ℝ (Fin d)) ∈ S} =
      RGGDetect.unifSphere d {x | (x : EuclideanSpace ℝ (Fin d)) ∈ S} := by
  have hm1 : MeasurableSet {x : RGGDetect.Sph d | e (x : EuclideanSpace ℝ (Fin d)) ∈ S} :=
    (e.continuous.measurable.comp measurable_subtype_coe) hS
  have hm2 : MeasurableSet {x : RGGDetect.Sph d | (x : EuclideanSpace ℝ (Fin d)) ∈ S} :=
    measurable_subtype_coe hS
  unfold RGGDetect.unifSphere
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.toSphere_apply' _ hm1, Measure.toSphere_apply' _ hm2]
  congr 1

  have hcone : Ioo (0 : ℝ) 1 • (Subtype.val '' {x : RGGDetect.Sph d | e (x : EuclideanSpace ℝ (Fin d)) ∈ S})
      = e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' {x : RGGDetect.Sph d | (x : EuclideanSpace ℝ (Fin d)) ∈ S})) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨r, hr, e x, ⟨⟨e x, by simp⟩, hx, rfl⟩, ?_⟩
      simp
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, hy⟩
      refine ⟨r, hr, e.symm x, ⟨⟨e.symm x, by simp⟩, by simpa using hx, rfl⟩, ?_⟩
      apply e.injective; simpa using hy
  rw [hcone, (LinearIsometryEquiv.measurePreserving e).measure_preimage_emb
    e.toHomeomorph.measurableEmbedding]

theorem unifSphere_prob (d : ℕ) (hd : 1 ≤ d) : IsProbabilityMeasure (RGGDetect.unifSphere d) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  constructor
  unfold RGGDetect.unifSphere
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (fun h => (Measure.toSphere_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Measure.measure_univ_eq_zero.mp h)) (measure_ne_top _ _)

theorem cap_indep (d : ℕ) (y y' : RGGDetect.Sph d) (τ : ℝ) :
    RGGDetect.unifSphere d {x | τ ≤ RGGDetect.ip x y'} =
      RGGDetect.unifSphere d {x | τ ≤ RGGDetect.ip x y} := by
  set E := EuclideanSpace ℝ (Fin d)
  have hn : ‖(y : E)‖ = ‖(y' : E)‖ := by
    rw [mem_sphere_zero_iff_norm.mp y.2, mem_sphere_zero_iff_norm.mp y'.2]
  set R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ ((y : E) - (y' : E)))ᗮ
  have hRy : R (y : E) = y' := Submodule.reflection_sub hn
  have key : ∀ x : E, inner ℝ x (y' : E) = inner ℝ (R x) (y : E) := by
    intro x
    rw [← hRy, ← R.inner_map_map (R x) (y : E)]
    simp [R, Submodule.reflection_reflection]
  have hS : MeasurableSet {v : E | τ ≤ inner ℝ v (y : E)} :=
    measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable
  have := unifSphere_isom d R {v : E | τ ≤ inner ℝ v (y : E)} hS
  unfold RGGDetect.ip
  simp_rw [key]
  exact this

theorem ip_comm {d : ℕ} (x y : RGGDetect.Sph d) : RGGDetect.ip x y = RGGDetect.ip y x :=
  real_inner_comm _ _

theorem measurable_ip_left {d : ℕ} (y : RGGDetect.Sph d) :
    Measurable fun x : RGGDetect.Sph d => RGGDetect.ip x y :=
  ((continuous_subtype_val).inner continuous_const).measurable

theorem cap_eq_capProb (d : ℕ) (hd : 1 ≤ d) (y : RGGDetect.Sph d) (τ : ℝ) :
    (RGGDetect.unifSphere d).real {x | τ ≤ RGGDetect.ip x y} = RGGDetect.capProb d τ := by
  have := unifSphere_prob d hd
  unfold RGGDetect.capProb
  have hS : MeasurableSet {q : RGGDetect.Sph d × RGGDetect.Sph d | τ ≤ RGGDetect.ip q.1 q.2} :=
    measurableSet_le measurable_const
      ((continuous_subtype_val.comp continuous_fst).inner
        (continuous_subtype_val.comp continuous_snd)).measurable
  rw [measureReal_def, measureReal_def, Measure.prod_apply hS]
  have hsec : ∀ a : RGGDetect.Sph d,
      RGGDetect.unifSphere d (Prod.mk a ⁻¹' {q | τ ≤ RGGDetect.ip q.1 q.2}) =
        RGGDetect.unifSphere d {x | τ ≤ RGGDetect.ip x y} := by
    intro a
    have : Prod.mk a ⁻¹' {q : RGGDetect.Sph d × RGGDetect.Sph d | τ ≤ RGGDetect.ip q.1 q.2} =
        {x | τ ≤ RGGDetect.ip x a} := by
      ext x; simp [ip_comm a x]
    rw [this, cap_indep d y a τ]
  simp_rw [hsec, lintegral_const, measure_univ, mul_one]

noncomputable def unitPt (d : ℕ) (hd : 1 ≤ d) : RGGDetect.Sph d :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩

theorem tau_pos (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (h : RGGDetect.capProb d τ < 1 / 2) : 0 < τ := by
  by_contra hτ
  push Not at hτ
  have := unifSphere_prob d hd
  set y := unitPt d hd
  set E := EuclideanSpace ℝ (Fin d)
  set μ := RGGDetect.unifSphere d

  have hS : MeasurableSet {v : E | 0 ≤ inner ℝ v (y : E)} :=
    measurableSet_le measurable_const (continuous_id.inner continuous_const).measurable
  have hsym := unifSphere_isom d (LinearIsometryEquiv.neg ℝ) _ hS
  have hneg : {x : RGGDetect.Sph d | (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) (x : E) ∈
      {v : E | 0 ≤ inner ℝ v (y : E)}} = {x | RGGDetect.ip x y ≤ 0} := by
    ext x; simp [RGGDetect.ip, inner_neg_left]
  have hpos : {x : RGGDetect.Sph d | (x : E) ∈ {v : E | 0 ≤ inner ℝ v (y : E)}} =
      {x | 0 ≤ RGGDetect.ip x y} := rfl
  rw [hneg, hpos] at hsym
  have hcover : (Set.univ : Set (RGGDetect.Sph d)) ⊆
      {x | 0 ≤ RGGDetect.ip x y} ∪ {x | RGGDetect.ip x y ≤ 0} := by
    intro x _; rcases le_total 0 (RGGDetect.ip x y) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have h1 : (1 : ℝ) ≤ 2 * μ.real {x | 0 ≤ RGGDetect.ip x y} := by
    have := measureReal_mono (μ := μ) hcover
    have h2 := measureReal_union_le (μ := μ) {x | 0 ≤ RGGDetect.ip x y} {x | RGGDetect.ip x y ≤ 0}
    rw [probReal_univ] at this
    have h3 : μ.real {x | RGGDetect.ip x y ≤ 0} = μ.real {x | 0 ≤ RGGDetect.ip x y} := by
      simp only [measureReal_def]; exact congrArg ENNReal.toReal hsym
    linarith
  have hmono : μ.real {x | 0 ≤ RGGDetect.ip x y} ≤ μ.real {x | τ ≤ RGGDetect.ip x y} :=
    measureReal_mono fun x (hx : 0 ≤ _) => le_trans hτ hx
  rw [cap_eq_capProb d hd y τ] at hmono
  linarith

theorem exists_isom_pair {d : ℕ} (u v u' v' : RGGDetect.Sph d)
    (h : RGGDetect.ip u v = RGGDetect.ip u' v') :
    ∃ e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      e (u : EuclideanSpace ℝ (Fin d)) = u' ∧ e (v : EuclideanSpace ℝ (Fin d)) = v' := by
  set E := EuclideanSpace ℝ (Fin d)
  have nu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have nu' : ‖(u' : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u'.2
  have nv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have nv' : ‖(v' : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v'.2
  set R1 : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ ((u : E) - (u' : E)))ᗮ
  have h1 : R1 (u : E) = u' := Submodule.reflection_sub (by rw [nu, nu'])
  set c : E := R1 (v : E)
  have nc : ‖c‖ = ‖(v' : E)‖ := by rw [LinearIsometryEquiv.norm_map, nv, nv']
  have hc : inner ℝ (u' : E) c = inner ℝ (u' : E) (v' : E) := by
    calc inner ℝ (u' : E) c = inner ℝ (R1 (u : E)) (R1 (v : E)) := by rw [h1]
      _ = inner ℝ (u : E) (v : E) := R1.inner_map_map _ _
      _ = inner ℝ (u' : E) (v' : E) := h
  set R2 : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (c - (v' : E)))ᗮ
  have h2 : R2 c = v' := Submodule.reflection_sub nc
  have h3 : R2 (u' : E) = u' := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hcu : inner ℝ c (u' : E) = inner ℝ (v' : E) (u' : E) := by
      rw [real_inner_comm, hc, real_inner_comm]
    rw [inner_sub_left, hcu, sub_self]
  exact ⟨R1.trans R2, by simp [h1, h3], by simp [c] at h2; simpa using h2⟩

theorem pair_inv {d : ℕ} (u v u' v' : RGGDetect.Sph d)
    (h : RGGDetect.ip u v = RGGDetect.ip u' v') (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) :
    RGGDetect.unifSphere d {x | (RGGDetect.ip x u', RGGDetect.ip x v') ∈ B} =
      RGGDetect.unifSphere d {x | (RGGDetect.ip x u, RGGDetect.ip x v) ∈ B} := by
  set E := EuclideanSpace ℝ (Fin d)
  obtain ⟨e, heu, hev⟩ := exists_isom_pair u v u' v' h
  have hS : MeasurableSet {w : E | (inner ℝ w (u : E), inner ℝ w (v : E)) ∈ B} :=
    hB.preimage (((continuous_id.inner continuous_const).prodMk
      (continuous_id.inner continuous_const)).measurable)
  have key := unifSphere_isom d e.symm _ hS
  have hl : ∀ x : E, inner ℝ (e.symm x) (u : E) = inner ℝ x (u' : E) := by
    intro x; rw [← heu, ← e.inner_map_map (e.symm x) (u : E)]; simp
  have hr : ∀ x : E, inner ℝ (e.symm x) (v : E) = inner ℝ x (v' : E) := by
    intro x; rw [← hev, ← e.inner_map_map (e.symm x) (v : E)]; simp
  have e1 : {x : RGGDetect.Sph d | e.symm (x : E) ∈
      {w : E | (inner ℝ w (u : E), inner ℝ w (v : E)) ∈ B}} =
      {x | (RGGDetect.ip x u', RGGDetect.ip x v') ∈ B} := by
    ext x
    change (inner ℝ (e.symm (x : E)) (u : E), inner ℝ (e.symm (x : E)) (v : E)) ∈ B ↔
      (inner ℝ (x : E) (u' : E), inner ℝ (x : E) (v' : E)) ∈ B
    rw [hl, hr]
  have e2 : {x : RGGDetect.Sph d | (x : E) ∈
      {w : E | (inner ℝ w (u : E), inner ℝ w (v : E)) ∈ B}} =
      {x | (RGGDetect.ip x u, RGGDetect.ip x v) ∈ B} := rfl
  rw [e1, e2] at key
  exact key

theorem trig_three (A B α β γ : ℝ) :
    Real.sin (γ - α) * (A * Real.cos β + B * Real.sin β) =
      Real.sin (γ - β) * (A * Real.cos α + B * Real.sin α) + Real.sin (β - α) * (A * Real.cos γ + B * Real.sin γ) := by
  simp only [Real.sin_sub]
  ring

theorem between (A B τ α β γ : ℝ) (hτ : 0 ≤ τ) (hαβ : α ≤ β) (hβγ : β ≤ γ) (hγα : γ - α < Real.pi)
    (hα : τ ≤ A * Real.cos α + B * Real.sin α) (hγ : τ ≤ A * Real.cos γ + B * Real.sin γ) :
    τ ≤ A * Real.cos β + B * Real.sin β := by
  rcases eq_or_lt_of_le (hαβ.trans hβγ) with h | h
  · have h1 : α = β := le_antisymm hαβ (h ▸ hβγ)
    rw [← h1]; exact hα
  have hs : 0 < Real.sin (γ - α) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hγα
  have hx : 0 ≤ Real.sin (γ - β) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hy : 0 ≤ Real.sin (β - α) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsum : Real.sin (γ - α) ≤ Real.sin (γ - β) + Real.sin (β - α) := by
    have e : γ - α = (γ - β) + (β - α) := by ring
    rw [e, Real.sin_add]
    have c1 : Real.cos (β - α) ≤ 1 := Real.cos_le_one _
    have c2 : Real.cos (γ - β) ≤ 1 := Real.cos_le_one _
    nlinarith [mul_le_mul_of_nonneg_left c1 hx, mul_le_mul_of_nonneg_left c2 hy]
  have key := trig_three A B α β γ
  have : Real.sin (γ - α) * τ ≤ Real.sin (γ - α) * (A * Real.cos β + B * Real.sin β) := by
    rw [key]
    nlinarith [mul_le_mul_of_nonneg_left hα hx, mul_le_mul_of_nonneg_left hγ hy]
  exact le_of_mul_le_mul_left this hs

noncomputable def gv {d : ℕ} (b b' : RGGDetect.Sph d) (δ θ : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (Real.sin (δ - θ) / Real.sin δ) • (b : EuclideanSpace ℝ (Fin d)) +
    (Real.sin θ / Real.sin δ) • (b' : EuclideanSpace ℝ (Fin d))

theorem inner_gv {d : ℕ} (b b' : RGGDetect.Sph d) (δ : ℝ) (hs : Real.sin δ ≠ 0)
    (hbb : RGGDetect.ip b b' = Real.cos δ) (θ φ : ℝ) :
    inner ℝ (gv b b' δ θ) (gv b b' δ φ) = Real.cos (θ - φ) := by
  set E := EuclideanSpace ℝ (Fin d)
  have nb : inner ℝ (b : E) (b : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp b.2]; norm_num
  have nb' : inner ℝ (b' : E) (b' : E) = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp b'.2]; norm_num
  have hb : inner ℝ (b : E) (b' : E) = Real.cos δ := hbb
  have hb2 : inner ℝ (b' : E) (b : E) = Real.cos δ := by rw [real_inner_comm]; exact hb
  unfold gv
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    nb, nb', hb, hb2]
  rw [Real.sin_sub, Real.sin_sub, Real.cos_sub]
  field_simp
  linear_combination (-(Real.sin φ * Real.sin θ)) * Real.sin_sq_add_cos_sq δ

noncomputable def gpt {d : ℕ} (b b' : RGGDetect.Sph d) (δ : ℝ) (hs : Real.sin δ ≠ 0)
    (hbb : RGGDetect.ip b b' = Real.cos δ) (θ : ℝ) : RGGDetect.Sph d :=
  ⟨gv b b' δ θ, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
      inner_gv b b' δ hs hbb θ θ, sub_self, Real.cos_zero, one_pow]⟩

theorem ip_gpt {d : ℕ} (b b' : RGGDetect.Sph d) (δ : ℝ) (hs : Real.sin δ ≠ 0)
    (hbb : RGGDetect.ip b b' = Real.cos δ) (x : RGGDetect.Sph d) (θ : ℝ) :
    RGGDetect.ip x (gpt b b' δ hs hbb θ) =
      RGGDetect.ip x b * Real.cos θ +
        ((RGGDetect.ip x b' - Real.cos δ * RGGDetect.ip x b) / Real.sin δ) * Real.sin θ := by
  unfold RGGDetect.ip gpt gv
  simp only [inner_add_right, real_inner_smul_right]
  rw [Real.sin_sub]
  field_simp
  ring

theorem wedge_bound (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) (b b' : RGGDetect.Sph d) (δ : ℝ)
    (hδ0 : 0 < δ) (hδπ : δ < Real.pi) (hbb : RGGDetect.ip b b' = Real.cos δ) (K : ℕ)
    (hK : (K : ℝ) * δ ≤ Real.pi) :
    (K : ℝ) * (RGGDetect.unifSphere d).real {x | τ ≤ RGGDetect.ip x b ∧ RGGDetect.ip x b' < τ}
      ≤ 1 := by
  have hP := unifSphere_prob d hd
  have hs : Real.sin δ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ).ne'
  set c : ℕ → RGGDetect.Sph d := fun k => gpt b b' δ hs hbb (k * δ)
  set D : ℕ → Set (RGGDetect.Sph d) :=
    fun k => {x | τ ≤ RGGDetect.ip x (c k) ∧ RGGDetect.ip x (c (k + 1)) < τ}
  set B : Set (ℝ × ℝ) := {q | τ ≤ q.1 ∧ q.2 < τ}
  have hBm : MeasurableSet B :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_snd measurable_const)

  have hDk : ∀ k, RGGDetect.unifSphere d (D k) =
      RGGDetect.unifSphere d {x | τ ≤ RGGDetect.ip x b ∧ RGGDetect.ip x b' < τ} := by
    intro k
    have hip : RGGDetect.ip (c k) (c (k + 1)) = RGGDetect.ip b b' := by
      show inner ℝ (gv b b' δ (k * δ)) (gv b b' δ ((k + 1 : ℕ) * δ)) = _
      rw [inner_gv b b' δ hs hbb, hbb]
      push_cast
      rw [show (k : ℝ) * δ - (k + 1) * δ = -δ by ring, Real.cos_neg]
    exact pair_inv b b' (c k) (c (k + 1)) hip.symm B hBm
  have hDm : ∀ k, MeasurableSet (D k) := fun k =>
    (measurableSet_le measurable_const (measurable_ip_left _)).inter
      (measurableSet_lt (measurable_ip_left _) measurable_const)

  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) D := by
    have main : ∀ k l, k < l → l < K → Disjoint (D k) (D l) := by
      intro k l hkl hlK
      rw [Set.disjoint_left]
      rintro x ⟨hk1, hk2⟩ ⟨hl1, _⟩
      rcases Nat.lt_or_ge (k + 1) l with h | h
      ·
        have := between (RGGDetect.ip x b)
          ((RGGDetect.ip x b' - Real.cos δ * RGGDetect.ip x b) / Real.sin δ) τ
          (k * δ) ((k + 1 : ℕ) * δ) (l * δ) hτ
          (by push_cast; nlinarith) (by
            have : ((k + 1 : ℕ) : ℝ) ≤ l := by exact_mod_cast h.le
            nlinarith)
          (by
            have h1 : ((l : ℝ) - k) ≤ K - 1 := by
              have : (l : ℝ) + 1 ≤ K := by exact_mod_cast hlK
              linarith
            have h2 : ((l : ℝ) - k) * δ ≤ (K - 1) * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
            nlinarith)
          (by rw [← ip_gpt b b' δ hs hbb]; exact hk1)
          (by rw [← ip_gpt b b' δ hs hbb]; exact hl1)
        rw [← ip_gpt b b' δ hs hbb] at this
        exact absurd this (not_le.mpr hk2)
      · have hl : l = k + 1 := le_antisymm h hkl
        subst hl
        exact absurd hl1 (not_le.mpr hk2)
    intro k hk l hl hkl
    rcases Nat.lt_or_gt_of_ne hkl with h | h
    · exact main k l h (Finset.mem_range.mp hl)
    · exact (main l k h (Finset.mem_range.mp hk)).symm
  have hunion := measure_biUnion_finset (μ := RGGDetect.unifSphere d) hdisj (fun k _ => hDm k)
  have hle : RGGDetect.unifSphere d (⋃ k ∈ Finset.range K, D k) ≤ 1 := prob_le_one
  rw [hunion] at hle
  simp_rw [hDk, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  rw [measureReal_def]
  have hfin : RGGDetect.unifSphere d {x | τ ≤ RGGDetect.ip x b ∧ RGGDetect.ip x b' < τ} ≠ ⊤ :=
    measure_ne_top _ _
  have := ENNReal.toReal_mono ENNReal.one_ne_top hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  simpa using this

end RGGThreshold.RBD

open MeasureTheory Set

namespace RGGThreshold.RBD
open RGGDetect

lemma capProfile_cont (n : ℕ) (hn : 2 ≤ n) :
    Continuous (GaussianPerimeter.capProfile n) := by
  unfold GaussianPerimeter.capProfile
  have hα : (0:ℝ) ≤ ((n:ℝ) - 2) / 2 := by
    have : (2:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact (continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr hα)

lemma capNormalizer_lb (n : ℕ) (hn : 2 ≤ n) :
    1 / Real.sqrt n ≤ GaussianPerimeter.capNormalizer n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  set c := 1 / Real.sqrt n with hc
  have hcpos : 0 < c := by positivity
  have hc2 : c ^ 2 = 1 / n := by
    rw [hc, div_pow, Real.sq_sqrt hnpos.le]; ring
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (Real.sqrt_pos.2 hnpos)]
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  set α : ℝ := ((n:ℝ) - 2) / 2 with hα
  have hα0 : 0 ≤ α := by rw [hα]; linarith

  have hpt : ∀ u ∈ Set.uIcc (-c) c, 1 / 2 ≤ GaussianPerimeter.capProfile n u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have hu2 : u ^ 2 ≤ 1 / n := by
      rw [← hc2]; exact sq_le_sq' hu.1 hu.2
    unfold GaussianPerimeter.capProfile
    rw [← hα]
    have hb0 : 0 ≤ 1 - u ^ 2 := by
      have : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one hnpos]; linarith
      linarith
    have hb1 : 1 - u ^ 2 ≤ 1 := by nlinarith
    rcases le_or_gt 1 α with h1 | h1
    · have := one_add_mul_self_le_rpow_one_add (s := -u ^ 2) (by linarith) h1
      have e : 1 + -u ^ 2 = 1 - u ^ 2 := by ring
      rw [e] at this
      have : α * u ^ 2 ≤ 1 / 2 := by
        calc α * u ^ 2 ≤ α * (1 / n) := mul_le_mul_of_nonneg_left hu2 hα0
          _ ≤ 1 / 2 := by
            rw [hα]; field_simp; linarith
      nlinarith
    · have : (1 - u ^ 2) ^ (1:ℝ) ≤ (1 - u ^ 2) ^ α :=
        Real.rpow_le_rpow_of_exponent_ge' hb0 hb1 hα0 h1.le
      rw [Real.rpow_one] at this
      have : u ^ 2 ≤ 1 / 2 := le_trans hu2 (by rw [div_le_div_iff₀ hnpos (by norm_num)]; linarith)
      linarith
  have hint : IntervalIntegrable (GaussianPerimeter.capProfile n) volume (-1) 1 :=
    (capProfile_cont n hn).intervalIntegrable _ _
  have hnonneg : ∀ u ∈ Set.Ioc (-1:ℝ) 1, 0 ≤ GaussianPerimeter.capProfile n u := by
    intro u hu; unfold GaussianPerimeter.capProfile
    apply Real.rpow_nonneg
    have : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    linarith
  have h1 : ∫ u in (-c)..c, GaussianPerimeter.capProfile n u ≤ GaussianPerimeter.capNormalizer n := by
    unfold GaussianPerimeter.capNormalizer
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) hc1
    · exact (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hnonneg)
    · exact hint
  have h2 : ∫ u in (-c)..c, (1 / 2 : ℝ) ≤ ∫ u in (-c)..c, GaussianPerimeter.capProfile n u :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((capProfile_cont n hn).intervalIntegrable _ _) (fun u hu => hpt u (by
        rw [Set.uIcc_of_le (by linarith)]; exact hu))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

lemma cap_tail (n : ℕ) (hn : 2 ≤ n) (v : Sph (n + 1)) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    unifSphere (n + 1) {x | t ≤ ip x v} ≤ ENNReal.ofReal (Real.exp (-(t ^ 2 * n / 2)) / t) := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by simp
  have hset : {x : Sph (n + 1) | t ≤ ip x v} =
      {u : Sph (n + 1) | t ≤ inner ℝ (v : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1)))} := by
    ext x; simp only [Set.mem_setOf_eq, ip]; rw [real_inner_comm]
  have h1 := GaussianPerimeter.uniformSphere_cap_le_capTail n hn hv ht ht1
  have h2 := GaussianPerimeter.capTail_le hn ht ht1.le
  rw [hset]
  refine le_trans (le_of_eq_of_le rfl h1) (ENNReal.ofReal_le_ofReal (h2.trans ?_))
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hcN := capNormalizer_lb n hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hnum0 : 0 ≤ (1 - t ^ 2) ^ ((n:ℝ) / 2) := by
    apply Real.rpow_nonneg; nlinarith
  have hnum : (1 - t ^ 2) ^ ((n:ℝ) / 2) ≤ Real.exp (-(t ^ 2 * n / 2)) := by
    have e : Real.exp (-(t ^ 2 * n / 2)) = Real.exp (-t ^ 2) ^ ((n:ℝ) / 2) := by
      rw [← Real.exp_mul]; ring_nf
    rw [e]
    apply Real.rpow_le_rpow (by nlinarith) _ (by positivity)
    have := Real.add_one_le_exp (-t ^ 2); linarith
  have hden : t ≤ (n:ℝ) * t * GaussianPerimeter.capNormalizer n := by
    have h3 : 1 ≤ (n:ℝ) * GaussianPerimeter.capNormalizer n := by
      calc (1:ℝ) ≤ Real.sqrt n := by
              rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
        _ = (n:ℝ) * (1 / Real.sqrt n) := by
              field_simp; rw [Real.sq_sqrt hnpos.le]
        _ ≤ (n:ℝ) * GaussianPerimeter.capNormalizer n := mul_le_mul_of_nonneg_left hcN hnpos.le
    nlinarith
  exact div_le_div₀ (Real.exp_pos _).le hnum ht hden

noncomputable def negPt {d : ℕ} (v : Sph d) : Sph d := ⟨-(v : EuclideanSpace ℝ (Fin d)), by simp⟩

lemma ip_negPt {d : ℕ} (x v : Sph d) : ip x (negPt v) = - ip x v := by
  simp [ip, negPt, inner_neg_right]

lemma abs_tail (n : ℕ) (hn : 2 ≤ n) (v : Sph (n + 1)) (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    unifSphere (n + 1) {x | t ≤ |ip x v|} ≤ 2 * ENNReal.ofReal (Real.exp (-(t ^ 2 * n / 2)) / t) := by
  have hsub : {x : Sph (n + 1) | t ≤ |ip x v|} ⊆ {x | t ≤ ip x v} ∪ {x | t ≤ ip x (negPt v)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union, ip_negPt] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (cap_tail n hn v t ht ht1) (cap_tail n hn (negPt v) t ht ht1)
    _ = _ := by rw [two_mul]

end RGGThreshold.RBD

open MeasureTheory Set

namespace RGGThreshold.RBD
open RGGDetect

noncomputable def mu11 (d : ℕ) (τ : ℝ) (y₁ y₂ : Sph d) : ℝ :=
  (unifSphere d).real {x | τ ≤ ip x y₁ ∧ τ ≤ ip x y₂}

lemma mu11_nonneg (d : ℕ) (τ : ℝ) (y₁ y₂ : Sph d) : 0 ≤ mu11 d τ y₁ y₂ := measureReal_nonneg

lemma mu11_le_one (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (y₁ y₂ : Sph d) : mu11 d τ y₁ y₂ ≤ 1 := by
  have := unifSphere_prob d hd
  exact measureReal_le_one

lemma mu11_close (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) (a b b' : Sph d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) (hbb : ip b b' = Real.sqrt (1 - s ^ 2)) :
    |mu11 d τ a b - mu11 d τ a b'| ≤ 2 * s := by
  have := unifSphere_prob d hd
  set δ := Real.arcsin s with hδ
  have hδ0 : 0 < δ := Real.arcsin_pos.2 hs0
  have hδ2 : δ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two s
  have hsin : Real.sin δ = s := Real.sin_arcsin (by linarith) hs1
  have hcos : Real.cos δ = Real.sqrt (1 - s ^ 2) := Real.cos_arcsin s
  have hjordan := Real.mul_le_sin hδ0.le hδ2
  rw [hsin] at hjordan
  have hpi := Real.pi_pos
  have hδs : δ ≤ Real.pi / 2 * s := by
    have : 2 / Real.pi * δ * (Real.pi / 2) ≤ s * (Real.pi / 2) :=
      mul_le_mul_of_nonneg_right hjordan (by positivity)
    have e : 2 / Real.pi * δ * (Real.pi / 2) = δ := by field_simp
    linarith
  set K := ⌊1 / s⌋₊ with hK
  have h1s : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
  have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast h1s)
  have hKle : (K : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
  have hKlt : 1 / s < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKs : (K : ℝ) * s ≤ 1 := by rw [le_div_iff₀ hs0] at hKle; linarith
  have hKs2 : 1 < (K : ℝ) * s + s := by
    rw [div_lt_iff₀ hs0] at hKlt; linarith
  have hKδ : (K : ℝ) * δ ≤ Real.pi := by
    calc (K : ℝ) * δ ≤ K * (Real.pi / 2 * s) := mul_le_mul_of_nonneg_left hδs (by positivity)
      _ = Real.pi / 2 * (K * s) := by ring
      _ ≤ Real.pi / 2 * 1 := mul_le_mul_of_nonneg_left hKs (by positivity)
      _ ≤ Real.pi := by linarith
  have hδπ : δ < Real.pi := by linarith
  have hbb1 : ip b b' = Real.cos δ := by rw [hcos, hbb]
  have hbb2 : ip b' b = Real.cos δ := by rw [ip_comm, hbb1]
  have w1 := wedge_bound d hd τ hτ b b' δ hδ0 hδπ hbb1 K hKδ
  have w2 := wedge_bound d hd τ hτ b' b δ hδ0 hδπ hbb2 K hKδ
  have step : ∀ c c' : Sph d,
      mu11 d τ a c ≤ mu11 d τ a c' +
        (unifSphere d).real {x | τ ≤ ip x c ∧ ip x c' < τ} := by
    intro c c'
    unfold mu11
    calc (unifSphere d).real {x | τ ≤ ip x a ∧ τ ≤ ip x c}
        ≤ (unifSphere d).real ({x | τ ≤ ip x a ∧ τ ≤ ip x c'} ∪
            {x | τ ≤ ip x c ∧ ip x c' < τ}) := by
          refine measureReal_mono ?_ (measure_ne_top _ _)
          intro x hx
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
          by_cases h : τ ≤ ip x c'
          · left; exact ⟨hx.1, h⟩
          · right; exact ⟨hx.2, lt_of_not_ge h⟩
      _ ≤ _ := measureReal_union_le _ _
  have s1 := step b b'
  have s2 := step b' b
  set W1 := (unifSphere d).real {x | τ ≤ ip x b ∧ ip x b' < τ}
  set W2 := (unifSphere d).real {x | τ ≤ ip x b' ∧ ip x b < τ}
  have hW1 : 0 ≤ W1 := measureReal_nonneg
  have hW2 : 0 ≤ W2 := measureReal_nonneg
  have hW1' : W1 ≤ 2 * s := by nlinarith
  have hW2' : W2 ≤ 2 * s := by nlinarith
  rw [abs_le]; constructor <;> linarith

noncomputable def ePt (d : ℕ) (k : ℕ) (hk : k < d) : Sph d :=
  ⟨EuclideanSpace.single ⟨k, hk⟩ 1, by simp⟩

lemma ip_e01 (d : ℕ) (hd : 2 ≤ d) : ip (ePt d 0 (by omega)) (ePt d 1 (by omega)) = 0 := by
  simp [ip, ePt, EuclideanSpace.inner_single_left]

noncomputable def muPerp (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) : ℝ :=
  mu11 d τ (ePt d 0 (by omega)) (ePt d 1 (by omega))

lemma mu11_eq_of_ip (d : ℕ) (τ : ℝ) (u v u' v' : Sph d) (h : ip u v = ip u' v') :
    mu11 d τ u' v' = mu11 d τ u v := by
  have hB : MeasurableSet {q : ℝ × ℝ | τ ≤ q.1 ∧ τ ≤ q.2} :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_const measurable_snd)
  have := pair_inv u v u' v' h _ hB
  unfold mu11
  simp only [measureReal_def]
  exact congrArg ENNReal.toReal this

lemma mu11_perp (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) (a b : Sph d) (h : |ip a b| < 1) :
    |mu11 d τ a b - muPerp d hd τ| ≤ 2 * |ip a b| := by
  set E := EuclideanSpace ℝ (Fin d)
  set ρ := ip a b with hρ
  have hρ2 : ρ ^ 2 < 1 := by
    have := sq_abs ρ; nlinarith [abs_nonneg ρ]
  have hq : 0 < 1 - ρ ^ 2 := by linarith
  set q := Real.sqrt (1 - ρ ^ 2) with hqdef
  have hqpos : 0 < q := Real.sqrt_pos.2 hq
  have hqq : q * q = 1 - ρ ^ 2 := Real.mul_self_sqrt hq.le
  have naa : inner ℝ (a : E) (a : E) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  have nbb : inner ℝ (b : E) (b : E) = 1 := by
    rw [real_inner_self_eq_norm_sq]; simp
  have nab : inner ℝ (a : E) (b : E) = ρ := rfl
  have nba : inner ℝ (b : E) (a : E) = ρ := by rw [real_inner_comm]; exact nab
  set cv : E := (1 / q) • ((b : E) - ρ • (a : E)) with hcv
  have hca : inner ℝ (a : E) cv = 0 := by
    rw [hcv, inner_smul_right, inner_sub_right, inner_smul_right, naa, nab]; ring
  have hcb : inner ℝ (b : E) cv = q := by
    rw [hcv, inner_smul_right, inner_sub_right, inner_smul_right, nbb, nba]
    field_simp; nlinarith
  have hcc : inner ℝ cv cv = 1 := by
    rw [hcv, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, naa, nbb, nab, nba]
    simp only [RCLike.conj_to_real]
    field_simp; nlinarith
  have hcnorm : cv ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, hcc, one_pow]
  set c : Sph d := ⟨cv, hcnorm⟩
  have h1 : ip a c = ip (ePt d 0 (by omega)) (ePt d 1 (by omega)) := by
    rw [ip_e01 d hd]; exact hca
  have h2 : mu11 d τ a c = muPerp d hd τ := by
    unfold muPerp; exact (mu11_eq_of_ip d τ _ _ _ _ h1).symm
  rw [← h2]
  rcases eq_or_ne ρ 0 with h0 | h0
  · have : c = b := by
      apply Subtype.ext
      show cv = (b : E)
      rw [hcv, hqdef, h0]; simp
    rw [this, sub_self, abs_zero]; positivity
  · have hs0 : 0 < |ρ| := abs_pos.2 h0
    have hbc : ip b c = Real.sqrt (1 - |ρ| ^ 2) := by
      rw [sq_abs]; exact hcb
    exact mu11_close d (by omega) τ hτ a b c |ρ| hs0 h.le hbc

lemma measurable_ip_swap (d : ℕ) : Measurable fun q : Sph d × Sph d => ip q.2 q.1 :=
  ((continuous_subtype_val.comp continuous_snd).inner
    (continuous_subtype_val.comp continuous_fst)).measurable

lemma mu11_measurable (d : ℕ) (τ : ℝ) (a : Sph d) : Measurable (fun b => mu11 d τ a b) := by
  have hS : MeasurableSet {q : Sph d × Sph d | τ ≤ ip q.2 a ∧ τ ≤ ip q.2 q.1} :=
    (measurableSet_le measurable_const ((measurable_ip_left a).comp measurable_snd)).inter
      (measurableSet_le measurable_const (measurable_ip_swap d))
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

lemma integral_mu11 (d : ℕ) (hd : 1 ≤ d) (τ : ℝ) (a : Sph d) :
    ∫ b, mu11 d τ a b ∂(unifSphere d) = capProb d τ ^ 2 := by
  have := unifSphere_prob d hd
  set S : Set (Sph d × Sph d) := {q | τ ≤ ip q.2 a ∧ τ ≤ ip q.2 q.1} with hSdef
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const ((measurable_ip_left a).comp measurable_snd)).inter
      (measurableSet_le measurable_const (measurable_ip_swap d))
  have hp0 : 0 ≤ capProb d τ := measureReal_nonneg
  have e1 : ∀ b, mu11 d τ a b = (unifSphere d (Prod.mk b ⁻¹' S)).toReal := fun b => rfl
  simp_rw [e1]
  rw [integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  rw [← Measure.prod_apply hS, Measure.prod_apply_symm hS]
  have hsec : ∀ x : Sph d, unifSphere d ((fun b => (b, x)) ⁻¹' S) =
      {x | τ ≤ ip x a}.indicator (fun _ => ENNReal.ofReal (capProb d τ)) x := by
    intro x
    by_cases hx : τ ≤ ip x a
    · rw [Set.indicator_of_mem (show x ∈ {x : Sph d | τ ≤ ip x a} from hx)]
      have : (fun b => (b, x)) ⁻¹' S = {b | τ ≤ ip b x} := by
        ext b; simp [S, hx, ip_comm x b]
      rw [this, ← cap_eq_capProb d hd x τ, ofReal_measureReal]
    · rw [Set.indicator_of_notMem (show x ∉ {x : Sph d | τ ≤ ip x a} from hx)]
      have : (fun b => (b, x)) ⁻¹' S = ∅ := by
        ext b; simp [S, hx]
      rw [this, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator_const (measurableSet_le measurable_const (measurable_ip_left a)),
    ← ofReal_measureReal (μ := unifSphere d), cap_eq_capProb d hd a τ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hp0]
  ring

lemma mu11_approx (d : ℕ) (hd : 2 ≤ d) (τ : ℝ) (hτ : 0 ≤ τ) (r : ℝ) (hr1 : r < 1)
    (y₁ y₂ : Sph d) (hy : |ip y₁ y₂| ≤ r) :
    |mu11 d τ y₁ y₂ - capProb d τ ^ 2| ≤
      4 * r + (unifSphere d).real {x | r < |ip x (ePt d 0 (by omega))|} := by
  have hd1 : 1 ≤ d := by omega
  have := unifSphere_prob d hd1
  set a := ePt d 0 (by omega)
  set μp := muPerp d hd τ
  have hA := mu11_perp d hd τ hτ y₁ y₂ (lt_of_le_of_lt hy hr1)
  set bad := {x : Sph d | r < |ip x a|} with hbaddef
  have hbad : MeasurableSet bad :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_ip_left a))
  have hμp0 : 0 ≤ μp := mu11_nonneg _ _ _ _
  have hμp1 : μp ≤ 1 := mu11_le_one _ hd1 _ _ _
  have hpt : ∀ b, |mu11 d τ a b - μp| ≤ 2 * r + bad.indicator (1 : Sph d → ℝ) b := by
    intro b
    by_cases hb : b ∈ bad
    · rw [indicator_of_mem hb]
      have h0 := mu11_nonneg d τ a b
      have h1 := mu11_le_one d hd1 τ a b
      have hr0 : 0 ≤ r := le_trans (abs_nonneg _) hy
      rw [abs_le]; constructor <;> simp <;> linarith
    · rw [indicator_of_notMem hb]
      simp only [bad, Set.mem_ofPred_eq, not_lt] at hb
      rw [ip_comm] at hb
      have := mu11_perp d hd τ hτ a b (lt_of_le_of_lt hb hr1)
      linarith
  have hint : Integrable (fun b => mu11 d τ a b) (unifSphere d) :=
    Integrable.of_bound (mu11_measurable d τ a).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun b => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mu11_nonneg _ _ _ _)]; exact mu11_le_one _ hd1 _ _ _)
  have hI := integral_mu11 d hd1 τ a
  have hind : Integrable (bad.indicator (1 : Sph d → ℝ)) (unifSphere d) :=
    (integrable_const (1:ℝ)).indicator hbad
  have key : |capProb d τ ^ 2 - μp| ≤ 2 * r + (unifSphere d).real bad := by
    rw [← hI]
    have e : ∫ b, mu11 d τ a b ∂(unifSphere d) - μp = ∫ b, (mu11 d τ a b - μp) ∂(unifSphere d) := by
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [e]
    calc |∫ b, (mu11 d τ a b - μp) ∂(unifSphere d)|
        ≤ ∫ b, |mu11 d τ a b - μp| ∂(unifSphere d) := abs_integral_le_integral_abs
      _ ≤ ∫ b, (2 * r + bad.indicator (1 : Sph d → ℝ) b) ∂(unifSphere d) :=
          integral_mono (hint.sub (integrable_const _)).abs ((integrable_const _).add hind) hpt
      _ = 2 * r + (unifSphere d).real bad := by
          rw [integral_add (integrable_const _) hind, integral_const, probReal_univ, one_smul,
            integral_indicator_one hbad]
  have hyr : 2 * |ip y₁ y₂| ≤ 2 * r := by linarith
  rw [abs_le] at hA key ⊢; constructor <;> linarith

end RGGThreshold.RBD

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace RGGThreshold.RBD
open RGGDetect

section general
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α]

lemma prod_lintegral_pi (μ : Measure α) [IsProbabilityMeasure μ] (h : α → ℝ≥0∞)
    (hh : Measurable h) :
    ∫⁻ v, ∏ i, h (v i) ∂(Measure.pi fun _ : ι => μ) = ∏ _i : ι, ∫⁻ z, h z ∂μ := by
  have hind : iIndepFun (fun (i : ι) (v : ι → α) => h (v i)) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (X := fun _ => h) (fun _ => hh.aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => hh.comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl
  intro i _
  exact (measurePreserving_eval (fun _ => μ) i).lintegral_comp hh

lemma lint_split_le [DecidableEq ι] (μ : Measure α) [IsProbabilityMeasure μ]
    (T : Finset ι) (Φ : (ι → α) → ℝ≥0∞) (g : (ι → α) → α → ℝ≥0∞) (hg : ∀ x, Measurable (g x))
    (hdep : ∀ x x' : ι → α, (∀ i, i ∉ T → x i = x' i) → Φ x = Φ x' ∧ g x = g x')
    (B : ℝ≥0∞) (hB : ∀ x, Φ x * ∏ _i ∈ T, (∫⁻ z, g x z ∂μ) ≤ B) :
    ∫⁻ x, Φ x * ∏ i ∈ T, g x (x i) ∂(Measure.pi fun _ => μ) ≤ B := by
  let p : ι → Prop := fun i => i ∉ T
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => α) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => μ) p
  set F : (ι → α) → ℝ≥0∞ := fun x => Φ x * ∏ i ∈ T, g x (x i) with hF
  have h1 : ∫⁻ q, F (e.symm q) ∂((Measure.pi fun _ : Subtype p => μ).prod
      (Measure.pi fun _ : {i // ¬ p i} => μ)) = ∫⁻ x, F x ∂(Measure.pi fun _ => μ) :=
    hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding F
  rw [← h1]
  refine (lintegral_prod_le _).trans ?_
  obtain ⟨a₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hsymm : ∀ (u : ∀ _ : Subtype p, α) (v : ∀ _ : {i // ¬ p i}, α) (i : ι),
      e.symm (u, v) i = if h : p i then u ⟨i, h⟩ else v ⟨i, h⟩ := fun u v i => rfl
  have hsub : ∀ i, i ∈ T ↔ ¬ p i := fun i => by simp [p]
  calc ∫⁻ u, ∫⁻ v, F (e.symm (u, v)) ∂(Measure.pi fun _ : {i // ¬ p i} => μ)
        ∂(Measure.pi fun _ : Subtype p => μ)
      ≤ ∫⁻ u, B ∂(Measure.pi fun _ : Subtype p => μ) := by
        apply lintegral_mono; intro u
        set x₀ := e.symm (u, fun _ => a₀)
        have hagree : ∀ v, ∀ i, i ∉ T → e.symm (u, v) i = x₀ i := by
          intro v i hi
          rw [hsymm, show x₀ i = _ from hsymm u (fun _ => a₀) i, dif_pos hi, dif_pos hi]
        have hT : ∀ v (j : {i // ¬ p i}), e.symm (u, v) j.1 = v j := by
          intro v j; rw [hsymm, dif_neg j.2]
        have hprod : ∀ v, F (e.symm (u, v)) = Φ x₀ * ∏ j : {i // ¬ p i}, g x₀ (v j) := by
          intro v
          obtain ⟨h1, h2⟩ := hdep _ _ (hagree v)
          simp only [hF]; rw [h1, h2]; congr 1
          rw [Finset.prod_subtype T hsub]
          exact Finset.prod_congr rfl (fun j _ => by rw [hT v j])
        simp_rw [hprod]
        have hm : Measurable (fun v : {i // ¬ p i} → α => ∏ j, g x₀ (v j)) :=
          Finset.measurable_prod _ (fun j _ => (hg x₀).comp (measurable_pi_apply j))
        rw [lintegral_const_mul _ hm, prod_lintegral_pi μ _ (hg x₀)]
        calc Φ x₀ * ∏ _j : {i // ¬ p i}, ∫⁻ z, g x₀ z ∂μ
            = Φ x₀ * ∏ _i ∈ T, ∫⁻ z, g x₀ z ∂μ := by
              rw [Finset.prod_subtype T hsub]
          _ ≤ B := hB x₀
    _ = B := by rw [lintegral_const, measure_univ, mul_one]

lemma chernoff_pi [DecidableEq ι] (μ : Measure α) [IsProbabilityMeasure μ] (T : Finset ι)
    (G : Set (ι → α)) (w : (ι → α) → α → ℝ) (hw : ∀ x, Measurable (w x))
    (hdep : ∀ x x' : ι → α, (∀ i, i ∉ T → x i = x' i) → (x ∈ G ↔ x' ∈ G) ∧ w x = w x')
    (lam t c : ℝ) (hlam : 0 ≤ lam)
    (hmgf : ∀ x ∈ G, ∫⁻ z, ENNReal.ofReal (Real.exp (lam * w x z)) ∂μ ≤
      ENNReal.ofReal (Real.exp c))
    (hS : MeasurableSet {x | x ∈ G ∧ t ≤ ∑ i ∈ T, w x (x i)}) :
    (Measure.pi fun _ => μ) {x | x ∈ G ∧ t ≤ ∑ i ∈ T, w x (x i)} ≤
      ENNReal.ofReal (Real.exp (-(lam * t) + c * T.card)) := by
  classical
  rw [← lintegral_indicator_one hS]
  set Φ : (ι → α) → ℝ≥0∞ := fun x => G.indicator (fun _ => ENNReal.ofReal (Real.exp (-(lam * t)))) x
    with hΦ
  set g : (ι → α) → α → ℝ≥0∞ := fun x z => ENNReal.ofReal (Real.exp (lam * w x z)) with hg
  calc ∫⁻ x, {x | x ∈ G ∧ t ≤ ∑ i ∈ T, w x (x i)}.indicator 1 x ∂(Measure.pi fun _ => μ)
      ≤ ∫⁻ x, Φ x * ∏ i ∈ T, g x (x i) ∂(Measure.pi fun _ => μ) := by
        apply lintegral_mono; intro x
        by_cases hx : x ∈ {x | x ∈ G ∧ t ≤ ∑ i ∈ T, w x (x i)}
        · rw [indicator_of_mem hx]
          obtain ⟨hG, ht⟩ := hx
          simp only [Φ, g, indicator_of_mem hG, Pi.one_apply]
          rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_add,
            ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply Real.one_le_exp
          rw [← Finset.mul_sum]; nlinarith
        · rw [indicator_of_notMem hx]; exact bot_le
    _ ≤ _ := by
        apply lint_split_le μ T Φ g
          (fun x => ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ((hw x).const_mul lam)))
        · intro x x' h; obtain ⟨h1, h2⟩ := hdep x x' h
          constructor
          · simp only [Φ]
            by_cases hx : x ∈ G
            · rw [indicator_of_mem hx, indicator_of_mem (h1.1 hx)]
            · rw [indicator_of_notMem hx, indicator_of_notMem (fun h' => hx (h1.2 h'))]
          · simp only [g]; rw [h2]
        · intro x
          by_cases hx : x ∈ G
          · simp only [Φ, indicator_of_mem hx]
            calc ENNReal.ofReal (Real.exp (-(lam * t))) * ∏ _i ∈ T, ∫⁻ z, g x z ∂μ
                ≤ ENNReal.ofReal (Real.exp (-(lam * t))) * ∏ _i ∈ T, ENNReal.ofReal (Real.exp c) := by
                  gcongr with i hi; exact hmgf x hx
              _ = _ := by
                  rw [Finset.prod_const, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
                    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
                  congr 2; ring
          · simp only [Φ, indicator_of_notMem hx, zero_mul]; exact bot_le

end general

lemma exp_le_quad (u : ℝ) (hu : |u| ≤ 1) : Real.exp u ≤ 1 + u + u ^ 2 := by
  have := Real.abs_exp_sub_one_sub_id_le hu
  have := (abs_le.1 this).2; linarith

lemma mgf_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (lam : ℝ)
    (W V : α → ℝ) (hW : Measurable W) (hWi : Integrable W μ) (hVi : Integrable V μ)
    (hlW : ∀ z, |lam * W z| ≤ 1) (hWV : ∀ z, W z ^ 2 ≤ V z) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lam * W z)) ∂μ ≤
      ENNReal.ofReal (Real.exp (lam * ∫ z, W z ∂μ + lam ^ 2 * ∫ z, V z ∂μ)) := by
  have hexpi : Integrable (fun z => Real.exp (lam * W z)) μ :=
    Integrable.of_bound ((hW.const_mul lam).exp).aestronglyMeasurable (Real.exp 1)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (le_trans (le_abs_self _) (hlW z)))
  rw [← ofReal_integral_eq_lintegral_ofReal hexpi
    (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have i1 : Integrable (fun z => 1 + lam * W z) μ := (integrable_const 1).add (hWi.const_mul lam)
  calc ∫ z, Real.exp (lam * W z) ∂μ ≤ ∫ z, (1 + lam * W z + lam ^ 2 * V z) ∂μ := by
        apply integral_mono hexpi (i1.add (hVi.const_mul _))
        intro z
        show Real.exp (lam * W z) ≤ 1 + lam * W z + lam ^ 2 * V z
        have h1 := exp_le_quad _ (hlW z)
        have h2 : (lam * W z) ^ 2 ≤ lam ^ 2 * V z := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (hWV z) (sq_nonneg _)
        linarith
    _ = 1 + lam * ∫ z, W z ∂μ + lam ^ 2 * ∫ z, V z ∂μ := by
        rw [integral_add i1 (hVi.const_mul _), integral_add (integrable_const 1) (hWi.const_mul lam),
          integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    _ ≤ _ := by
        have := Real.add_one_le_exp (lam * ∫ z, W z ∂μ + lam ^ 2 * ∫ z, V z ∂μ); linarith

end RGGThreshold.RBD

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace RGGThreshold.RBD
open RGGDetect

noncomputable def wt {d : ℕ} (τ p : ℝ) (y z : Sph d) : ℝ := (if τ ≤ ip y z then 1 else 0) - p

lemma wt_abs_le {d : ℕ} (τ p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y z : Sph d) :
    |wt τ p y z| ≤ 1 := by
  unfold wt; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma measurable_ip_right {d : ℕ} (y : Sph d) : Measurable fun z : Sph d => ip y z :=
  (continuous_const.inner continuous_subtype_val).measurable

lemma measurable_wt {d : ℕ} (τ p : ℝ) (y : Sph d) : Measurable (wt τ p y) := by
  unfold wt
  exact (Measurable.ite (measurableSet_le measurable_const (measurable_ip_right y))
    measurable_const measurable_const).sub_const _

lemma measurable_ip2 {n d : ℕ} (i j : Fin n) : Measurable fun x : Config n d => ip (x i) (x j) :=
  ((continuous_subtype_val.comp (continuous_apply i)).inner
    (continuous_subtype_val.comp (continuous_apply j))).measurable

lemma measurable_wt2 {n d : ℕ} (τ p : ℝ) (i j : Fin n) :
    Measurable fun x : Config n d => wt τ p (x i) (x j) := by
  unfold wt
  exact (Measurable.ite (measurableSet_le measurable_const (measurable_ip2 i j))
    measurable_const measurable_const).sub_const _

lemma mgf3 (d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : capProb d τ = p) (hp1 : p ≤ 1) (y : Sph d)
    (lam : ℝ) (hlam : |lam| ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lam * wt τ p y z)) ∂(unifSphere d) ≤
      ENNReal.ofReal (Real.exp (2 * lam ^ 2 * p)) := by
  have := unifSphere_prob d hd
  have hp0 : 0 ≤ p := hp ▸ measureReal_nonneg
  set A := {z : Sph d | τ ≤ ip y z} with hAdef
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_ip_right y)
  have hAp : (unifSphere d).real A = p := by
    rw [← hp, ← cap_eq_capProb d hd y τ]; congr 1; ext z; simp [A, ip_comm]
  have hWeq : (fun z => wt τ p y z) = fun z => A.indicator (1 : Sph d → ℝ) z - p := by
    funext z; unfold wt
    by_cases hz : τ ≤ ip y z
    · rw [if_pos hz, indicator_of_mem (show z ∈ A from hz)]; rfl
    · rw [if_neg hz, indicator_of_notMem (show z ∉ A from hz)]
  have hint1 : Integrable (A.indicator (1 : Sph d → ℝ)) (unifSphere d) :=
    (integrable_const 1).indicator hA
  have h := mgf_le (unifSphere d) lam (wt τ p y) (fun z => A.indicator (1 : Sph d → ℝ) z + p ^ 2)
    (measurable_wt τ p y)
    (by
      have : Integrable (fun z => A.indicator (1 : Sph d → ℝ) z - p) (unifSphere d) :=
        hint1.sub (integrable_const p)
      rw [← hWeq] at this; exact this)
    (hint1.add (integrable_const _))
    (fun z => by
      rw [abs_mul]
      have := wt_abs_le τ p hp0 hp1 y z
      nlinarith [abs_nonneg lam, abs_nonneg (wt τ p y z)])
    (fun z => by
      have e : wt τ p y z = A.indicator (1 : Sph d → ℝ) z - p := congrFun hWeq z
      rw [e]
      by_cases hz : z ∈ A
      · rw [indicator_of_mem hz]; simp only [Pi.one_apply]; nlinarith
      · rw [indicator_of_notMem hz]; nlinarith)
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  rw [hWeq, integral_sub hint1 (integrable_const _), integral_add hint1 (integrable_const _),
    integral_indicator_one hA, integral_const, integral_const, probReal_univ, one_smul, one_smul, hAp]
  nlinarith [mul_nonneg (sq_nonneg lam) (mul_nonneg hp0 (sub_nonneg.2 hp1))]

lemma mgf4 (d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : capProb d τ = p) (hp1 : p ≤ 1) (y₁ y₂ : Sph d)
    (lam : ℝ) (hlam : |lam| ≤ 1) (M : ℝ) (hM : |mu11 d τ y₁ y₂ - p ^ 2| ≤ M) (hMp : M ≤ p ^ 2) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (lam * (wt τ p y₁ z * wt τ p y₂ z))) ∂(unifSphere d) ≤
      ENNReal.ofReal (Real.exp (|lam| * M + 5 * lam ^ 2 * p ^ 2)) := by
  have := unifSphere_prob d hd
  have hp0 : 0 ≤ p := hp ▸ measureReal_nonneg
  set A := {z : Sph d | τ ≤ ip y₁ z} with hAdef
  set B := {z : Sph d | τ ≤ ip y₂ z} with hBdef
  have hA : MeasurableSet A := measurableSet_le measurable_const (measurable_ip_right y₁)
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_ip_right y₂)
  have hAp : (unifSphere d).real A = p := by
    rw [← hp, ← cap_eq_capProb d hd y₁ τ]; congr 1; ext z; simp [A, ip_comm]
  have hBp : (unifSphere d).real B = p := by
    rw [← hp, ← cap_eq_capProb d hd y₂ τ]; congr 1; ext z; simp [B, ip_comm]
  have hABp : (unifSphere d).real (A ∩ B) = mu11 d τ y₁ y₂ := by
    unfold mu11; congr 1; ext z; simp [A, B, ip_comm]
  set iA := A.indicator (1 : Sph d → ℝ) with hiAdef
  set iB := B.indicator (1 : Sph d → ℝ) with hiBdef
  set iAB := (A ∩ B).indicator (1 : Sph d → ℝ) with hiABdef
  have hiA : Integrable iA (unifSphere d) := (integrable_const 1).indicator hA
  have hiB : Integrable iB (unifSphere d) := (integrable_const 1).indicator hB
  have hiAB : Integrable iAB (unifSphere d) := (integrable_const 1).indicator (hA.inter hB)
  have hWeq : (fun z => wt τ p y₁ z * wt τ p y₂ z) =
      fun z => iAB z - p * iA z - p * iB z + p ^ 2 := by
    funext z; unfold wt
    by_cases h1 : τ ≤ ip y₁ z <;> by_cases h2 : τ ≤ ip y₂ z
    · rw [if_pos h1, if_pos h2]
      simp only [iA, iB, iAB, indicator_of_mem (show z ∈ A from h1),
        indicator_of_mem (show z ∈ B from h2), indicator_of_mem (show z ∈ A ∩ B from ⟨h1, h2⟩),
        Pi.one_apply]; ring
    · rw [if_pos h1, if_neg h2]
      simp only [iA, iB, iAB, indicator_of_mem (show z ∈ A from h1),
        indicator_of_notMem (show z ∉ B from h2),
        indicator_of_notMem (show z ∉ A ∩ B from fun h => h2 h.2), Pi.one_apply]; ring
    · rw [if_neg h1, if_pos h2]
      simp only [iA, iB, iAB, indicator_of_notMem (show z ∉ A from h1),
        indicator_of_mem (show z ∈ B from h2),
        indicator_of_notMem (show z ∉ A ∩ B from fun h => h1 h.1), Pi.one_apply]; ring
    · rw [if_neg h1, if_neg h2]
      simp only [iA, iB, iAB, indicator_of_notMem (show z ∉ A from h1),
        indicator_of_notMem (show z ∉ B from h2),
        indicator_of_notMem (show z ∉ A ∩ B from fun h => h1 h.1)]; ring
  have hWV : ∀ z, (wt τ p y₁ z * wt τ p y₂ z) ^ 2 ≤ iAB z + p ^ 2 * iA z + p ^ 2 * iB z + p ^ 4 := by
    intro z; unfold wt
    by_cases h1 : τ ≤ ip y₁ z <;> by_cases h2 : τ ≤ ip y₂ z
    · rw [if_pos h1, if_pos h2]
      simp only [iA, iB, iAB, indicator_of_mem (show z ∈ A from h1),
        indicator_of_mem (show z ∈ B from h2), indicator_of_mem (show z ∈ A ∩ B from ⟨h1, h2⟩),
        Pi.one_apply]
      have : (1 - p) ^ 2 ≤ 1 := by nlinarith
      have : ((1 - p) * (1 - p)) ^ 2 ≤ 1 := by rw [mul_pow]; nlinarith [sq_nonneg (1 - p)]
      nlinarith [sq_nonneg p, pow_nonneg hp0 4]
    · rw [if_pos h1, if_neg h2]
      simp only [iA, iB, iAB, indicator_of_mem (show z ∈ A from h1),
        indicator_of_notMem (show z ∉ B from h2),
        indicator_of_notMem (show z ∉ A ∩ B from fun h => h2 h.2), Pi.one_apply]
      have : (1 - p) ^ 2 ≤ 1 := by nlinarith
      have e : ((1 - p) * (0 - p)) ^ 2 = (1 - p) ^ 2 * p ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg p, pow_nonneg hp0 4]
    · rw [if_neg h1, if_pos h2]
      simp only [iA, iB, iAB, indicator_of_notMem (show z ∉ A from h1),
        indicator_of_mem (show z ∈ B from h2),
        indicator_of_notMem (show z ∉ A ∩ B from fun h => h1 h.1), Pi.one_apply]
      have : (1 - p) ^ 2 ≤ 1 := by nlinarith
      have e : ((0 - p) * (1 - p)) ^ 2 = (1 - p) ^ 2 * p ^ 2 := by ring
      rw [e]; nlinarith [sq_nonneg p, pow_nonneg hp0 4]
    · rw [if_neg h1, if_neg h2]
      simp only [iA, iB, iAB, indicator_of_notMem (show z ∉ A from h1),
        indicator_of_notMem (show z ∉ B from h2),
        indicator_of_notMem (show z ∉ A ∩ B from fun h => h1 h.1)]
      nlinarith
  have hWi : Integrable (fun z => wt τ p y₁ z * wt τ p y₂ z) (unifSphere d) := by
    rw [hWeq]; exact ((hiAB.sub (hiA.const_mul p)).sub (hiB.const_mul p)).add (integrable_const _)
  have hVi : Integrable (fun z => iAB z + p ^ 2 * iA z + p ^ 2 * iB z + p ^ 4) (unifSphere d) :=
    ((hiAB.add (hiA.const_mul _)).add (hiB.const_mul _)).add (integrable_const _)
  have hWm : Measurable (fun z => wt τ p y₁ z * wt τ p y₂ z) :=
    (measurable_wt τ p y₁).mul (measurable_wt τ p y₂)
  have h := mgf_le (unifSphere d) lam _ _ hWm hWi hVi
    (fun z => by
      rw [abs_mul, abs_mul]
      have h1 := wt_abs_le τ p hp0 hp1 y₁ z
      have h2 := wt_abs_le τ p hp0 hp1 y₂ z
      have : |wt τ p y₁ z| * |wt τ p y₂ z| ≤ 1 := by
        nlinarith [abs_nonneg (wt τ p y₁ z), abs_nonneg (wt τ p y₂ z)]
      nlinarith [abs_nonneg lam, mul_nonneg (abs_nonneg (wt τ p y₁ z)) (abs_nonneg (wt τ p y₂ z))])
    hWV
  refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have JA : ∫ z, iA z ∂(unifSphere d) = p := by rw [hiAdef, integral_indicator_one hA, hAp]
  have JB : ∫ z, iB z ∂(unifSphere d) = p := by rw [hiBdef, integral_indicator_one hB, hBp]
  have JAB : ∫ z, iAB z ∂(unifSphere d) = mu11 d τ y₁ y₂ := by
    rw [hiABdef, integral_indicator_one (hA.inter hB), hABp]
  have JC : ∀ c : ℝ, ∫ _z, c ∂(unifSphere d) = c := fun c => by
    rw [integral_const, probReal_univ, one_smul]
  have hf1 : Integrable (fun z => iAB z - p * iA z) (unifSphere d) := hiAB.sub (hiA.const_mul p)
  have hf2 : Integrable (fun z => iAB z - p * iA z - p * iB z) (unifSphere d) :=
    hf1.sub (hiB.const_mul p)
  have hg1 : Integrable (fun z => iAB z + p ^ 2 * iA z) (unifSphere d) := hiAB.add (hiA.const_mul _)
  have hg2 : Integrable (fun z => iAB z + p ^ 2 * iA z + p ^ 2 * iB z) (unifSphere d) :=
    hg1.add (hiB.const_mul _)
  have iW : ∫ z, wt τ p y₁ z * wt τ p y₂ z ∂(unifSphere d) = mu11 d τ y₁ y₂ - p ^ 2 := by
    have I1 : ∫ z, (iAB z - p * iA z - p * iB z + p ^ 2) ∂(unifSphere d) =
        ∫ z, (iAB z - p * iA z - p * iB z) ∂(unifSphere d) + ∫ _z, p ^ 2 ∂(unifSphere d) :=
      integral_add hf2 (integrable_const _)
    have I2 : ∫ z, (iAB z - p * iA z - p * iB z) ∂(unifSphere d) =
        ∫ z, (iAB z - p * iA z) ∂(unifSphere d) - ∫ z, p * iB z ∂(unifSphere d) :=
      integral_sub hf1 (hiB.const_mul p)
    have I3 : ∫ z, (iAB z - p * iA z) ∂(unifSphere d) =
        ∫ z, iAB z ∂(unifSphere d) - ∫ z, p * iA z ∂(unifSphere d) :=
      integral_sub hiAB (hiA.const_mul p)
    rw [hWeq, I1, I2, I3, integral_const_mul, integral_const_mul, JA, JB, JAB, JC]
    ring
  have iV : ∫ z, (iAB z + p ^ 2 * iA z + p ^ 2 * iB z + p ^ 4) ∂(unifSphere d) =
      mu11 d τ y₁ y₂ + 2 * p ^ 3 + p ^ 4 := by
    have I1 : ∫ z, (iAB z + p ^ 2 * iA z + p ^ 2 * iB z + p ^ 4) ∂(unifSphere d) =
        ∫ z, (iAB z + p ^ 2 * iA z + p ^ 2 * iB z) ∂(unifSphere d) + ∫ _z, p ^ 4 ∂(unifSphere d) :=
      integral_add hg2 (integrable_const _)
    have I2 : ∫ z, (iAB z + p ^ 2 * iA z + p ^ 2 * iB z) ∂(unifSphere d) =
        ∫ z, (iAB z + p ^ 2 * iA z) ∂(unifSphere d) + ∫ z, p ^ 2 * iB z ∂(unifSphere d) :=
      integral_add hg1 (hiB.const_mul _)
    have I3 : ∫ z, (iAB z + p ^ 2 * iA z) ∂(unifSphere d) =
        ∫ z, iAB z ∂(unifSphere d) + ∫ z, p ^ 2 * iA z ∂(unifSphere d) :=
      integral_add hiAB (hiA.const_mul _)
    rw [I1, I2, I3, integral_const_mul, integral_const_mul, JA, JB, JAB, JC]
    ring
  rw [iW, iV]
  have hm1 : lam * (mu11 d τ y₁ y₂ - p ^ 2) ≤ |lam| * M := by
    calc lam * (mu11 d τ y₁ y₂ - p ^ 2) ≤ |lam * (mu11 d τ y₁ y₂ - p ^ 2)| := le_abs_self _
      _ = |lam| * |mu11 d τ y₁ y₂ - p ^ 2| := abs_mul _ _
      _ ≤ |lam| * M := mul_le_mul_of_nonneg_left hM (abs_nonneg _)
  have hmu : mu11 d τ y₁ y₂ ≤ 2 * p ^ 2 := by
    have := (abs_le.1 hM).2; linarith
  have hp3 : p ^ 3 ≤ p ^ 2 := by nlinarith [sq_nonneg p]
  have hp4 : p ^ 4 ≤ p ^ 2 := by nlinarith [sq_nonneg p, pow_nonneg hp0 3]
  have : lam ^ 2 * (mu11 d τ y₁ y₂ + 2 * p ^ 3 + p ^ 4) ≤ 5 * lam ^ 2 * p ^ 2 := by
    have : mu11 d τ y₁ y₂ + 2 * p ^ 3 + p ^ 4 ≤ 5 * p ^ 2 := by linarith
    nlinarith [sq_nonneg lam]
  linarith

end RGGThreshold.RBD

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace RGGThreshold.RBD
open RGGDetect

lemma side3 (n d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : capProb d τ = p) (hp1 : p ≤ 1)
    (s₁ : Fin n) (T : Finset (Fin n)) (hs₁ : s₁ ∉ T) (t lam σ : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hσ : σ ^ 2 = 1) :
    prior n d {x | x ∈ (univ : Set (Config n d)) ∧ t ≤ ∑ i ∈ T, σ * wt τ p (x s₁) (x i)} ≤
      ENNReal.ofReal (Real.exp (-(lam * t) + 2 * lam ^ 2 * p * T.card)) := by
  have := unifSphere_prob d hd
  have hσ1 : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  have hS : MeasurableSet {x : Config n d | x ∈ (univ : Set (Config n d)) ∧
      t ≤ ∑ i ∈ T, σ * wt τ p (x s₁) (x i)} := by
    show MeasurableSet ((univ : Set (Config n d)) ∩ {x | t ≤ ∑ i ∈ T, σ * wt τ p (x s₁) (x i)})
    exact MeasurableSet.univ.inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ (fun i _ => (measurable_wt2 τ p s₁ i).const_mul σ)))
  have h := chernoff_pi (unifSphere d) T univ (fun x z => σ * wt τ p (x s₁) z)
    (fun x => (measurable_wt τ p (x s₁)).const_mul σ)
    (fun x x' hxx => ⟨by simp, by rw [hxx s₁ hs₁]⟩) lam t (2 * lam ^ 2 * p) hlam0
    (fun x _ => by
      have e : (fun z => ENNReal.ofReal (Real.exp (lam * (σ * wt τ p (x s₁) z)))) =
          fun z => ENNReal.ofReal (Real.exp ((lam * σ) * wt τ p (x s₁) z)) := by
        funext z; ring_nf
      rw [e]
      have hl : |lam * σ| ≤ 1 := by rw [abs_mul, hσ1, mul_one, abs_of_nonneg hlam0]; exact hlam1
      have := mgf3 d hd τ p hp hp1 (x s₁) (lam * σ) hl
      rw [mul_pow, hσ, mul_one] at this
      exact this) hS
  exact h

lemma bound3 (n d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : capProb d τ = p) (hp1 : p ≤ 1)
    (s₁ : Fin n) (T : Finset (Fin n)) (hs₁ : s₁ ∉ T) (t lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) :
    prior n d {x | t ≤ |∑ i ∈ T, wt τ p (x s₁) (x i)|} ≤
      2 * ENNReal.ofReal (Real.exp (-(lam * t) + 2 * lam ^ 2 * p * T.card)) := by
  have hsub : {x : Config n d | t ≤ |∑ i ∈ T, wt τ p (x s₁) (x i)|} ⊆
      {x | x ∈ (univ : Set (Config n d)) ∧ t ≤ ∑ i ∈ T, (1:ℝ) * wt τ p (x s₁) (x i)} ∪
      {x | x ∈ (univ : Set (Config n d)) ∧ t ≤ ∑ i ∈ T, (-1:ℝ) * wt τ p (x s₁) (x i)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, mem_union, mem_univ, true_and, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at hx ⊢
    rcases le_abs'.1 hx with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (side3 n d hd τ p hp hp1 s₁ T hs₁ t lam 1 hlam0 hlam1 (by norm_num))
        (side3 n d hd τ p hp hp1 s₁ T hs₁ t lam (-1) hlam0 hlam1 (by norm_num))
    _ = _ := (two_mul _).symm

lemma side4 (n d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : capProb d τ = p) (hp1 : p ≤ 1)
    (s₁ s₂ : Fin n) (T : Finset (Fin n)) (h1 : s₁ ∉ T) (h2 : s₂ ∉ T) (t lam σ r M : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hσ : σ ^ 2 = 1)
    (hMr : ∀ y₁ y₂ : Sph d, |ip y₁ y₂| ≤ r → |mu11 d τ y₁ y₂ - p ^ 2| ≤ M) (hMp : M ≤ p ^ 2) :
    prior n d {x | x ∈ {x : Config n d | |ip (x s₁) (x s₂)| ≤ r} ∧
        t ≤ ∑ i ∈ T, σ * (wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i))} ≤
      ENNReal.ofReal (Real.exp (-(lam * t) + (lam * M + 5 * lam ^ 2 * p ^ 2) * T.card)) := by
  have := unifSphere_prob d hd
  have hσ1 : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs]; exact hσ
    nlinarith [abs_nonneg σ]
  have hS : MeasurableSet {x : Config n d | x ∈ {x : Config n d | |ip (x s₁) (x s₂)| ≤ r} ∧
        t ≤ ∑ i ∈ T, σ * (wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i))} := by
    show MeasurableSet ({x : Config n d | |ip (x s₁) (x s₂)| ≤ r} ∩
      {x | t ≤ ∑ i ∈ T, σ * (wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i))})
    exact (measurableSet_le (continuous_abs.measurable.comp (measurable_ip2 s₁ s₂))
      measurable_const).inter (measurableSet_le measurable_const
      (Finset.measurable_sum _ (fun i _ =>
        ((measurable_wt2 τ p s₁ i).mul (measurable_wt2 τ p s₂ i)).const_mul σ)))
  exact chernoff_pi (unifSphere d) T {x : Config n d | |ip (x s₁) (x s₂)| ≤ r}
    (fun x z => σ * (wt τ p (x s₁) z * wt τ p (x s₂) z))
    (fun x => ((measurable_wt τ p (x s₁)).mul (measurable_wt τ p (x s₂))).const_mul σ)
    (fun x x' hxx => ⟨by simp only [Set.mem_ofPred_eq]; rw [hxx s₁ h1, hxx s₂ h2],
      by rw [hxx s₁ h1, hxx s₂ h2]⟩) lam t _ hlam0
    (fun x hx => by
      have e : (fun z => ENNReal.ofReal (Real.exp (lam * (σ * (wt τ p (x s₁) z * wt τ p (x s₂) z))))) =
          fun z => ENNReal.ofReal (Real.exp ((lam * σ) * (wt τ p (x s₁) z * wt τ p (x s₂) z))) := by
        funext z; ring_nf
      rw [e]
      have hl : |lam * σ| ≤ 1 := by rw [abs_mul, hσ1, mul_one, abs_of_nonneg hlam0]; exact hlam1
      have := mgf4 d hd τ p hp hp1 (x s₁) (x s₂) (lam * σ) hl M (hMr _ _ hx) hMp
      rw [mul_pow, hσ, mul_one, abs_mul, hσ1, mul_one, abs_of_nonneg hlam0] at this
      exact this) hS

lemma bound4 (n d : ℕ) (hd : 1 ≤ d) (τ p : ℝ) (hp : capProb d τ = p) (hp1 : p ≤ 1)
    (s₁ s₂ : Fin n) (T : Finset (Fin n)) (h1 : s₁ ∉ T) (h2 : s₂ ∉ T) (t lam r M : ℝ)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (hMr : ∀ y₁ y₂ : Sph d, |ip y₁ y₂| ≤ r → |mu11 d τ y₁ y₂ - p ^ 2| ≤ M) (hMp : M ≤ p ^ 2) :
    prior n d {x | |ip (x s₁) (x s₂)| ≤ r ∧
        t ≤ |∑ i ∈ T, wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i)|} ≤
      2 * ENNReal.ofReal (Real.exp (-(lam * t) + (lam * M + 5 * lam ^ 2 * p ^ 2) * T.card)) := by
  have hsub : {x : Config n d | |ip (x s₁) (x s₂)| ≤ r ∧
        t ≤ |∑ i ∈ T, wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i)|} ⊆
      {x | x ∈ {x : Config n d | |ip (x s₁) (x s₂)| ≤ r} ∧
        t ≤ ∑ i ∈ T, (1:ℝ) * (wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i))} ∪
      {x | x ∈ {x : Config n d | |ip (x s₁) (x s₂)| ≤ r} ∧
        t ≤ ∑ i ∈ T, (-1:ℝ) * (wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i))} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, mem_union, one_mul, neg_one_mul, Finset.sum_neg_distrib] at hx ⊢
    rcases le_abs'.1 hx.2 with h | h
    · right; exact ⟨hx.1, by linarith⟩
    · left; exact ⟨hx.1, h⟩
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add
        (side4 n d hd τ p hp hp1 s₁ s₂ T h1 h2 t lam 1 r M hlam0 hlam1 (by norm_num) hMr hMp)
        (side4 n d hd τ p hp hp1 s₁ s₂ T h1 h2 t lam (-1) r M hlam0 hlam1 (by norm_num) hMr hMp)
    _ = _ := (two_mul _).symm

lemma bound_rho (n d : ℕ) (hd : 1 ≤ d) (s₁ s₂ : Fin n) (h : s₁ ≠ s₂) (r : ℝ) (B : ℝ≥0∞)
    (hB : ∀ y : Sph d, unifSphere d {z | r < |ip z y|} ≤ B) :
    prior n d {x | r < |ip (x s₁) (x s₂)|} ≤ B := by
  classical
  have := unifSphere_prob d hd
  have hS : MeasurableSet {x : Config n d | r < |ip (x s₁) (x s₂)|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_ip2 s₁ s₂))
  rw [← lintegral_indicator_one hS]
  set g : Config n d → Sph d → ℝ≥0∞ := fun x => {z : Sph d | r < |ip (x s₁) z|}.indicator 1
  have hmeas : ∀ y : Sph d, MeasurableSet {z : Sph d | r < |ip y z|} := fun y =>
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_ip_right y))
  have e : ∀ x : Config n d, {x : Config n d | r < |ip (x s₁) (x s₂)|}.indicator 1 x =
      (fun _ => (1 : ℝ≥0∞)) x * ∏ i ∈ ({s₂} : Finset (Fin n)), g x (x i) := by
    intro x
    rw [Finset.prod_singleton, one_mul]
    show {x : Config n d | r < |ip (x s₁) (x s₂)|}.indicator 1 x =
      {z : Sph d | r < |ip (x s₁) z|}.indicator 1 (x s₂)
    by_cases hx : r < |ip (x s₁) (x s₂)|
    · rw [indicator_of_mem (show x ∈ {x : Config n d | r < |ip (x s₁) (x s₂)|} from hx),
        indicator_of_mem (show x s₂ ∈ {z : Sph d | r < |ip (x s₁) z|} from hx)]
      rfl
    · rw [indicator_of_notMem (show x ∉ {x : Config n d | r < |ip (x s₁) (x s₂)|} from hx),
        indicator_of_notMem (show x s₂ ∉ {z : Sph d | r < |ip (x s₁) z|} from hx)]
  simp_rw [e]
  apply lint_split_le (unifSphere d) {s₂} (fun _ => 1) g
    (fun x => measurable_one.indicator (hmeas (x s₁)))
    (fun x x' hxx => ⟨rfl, by
      have : x s₁ = x' s₁ := hxx s₁ (by simp [h])
      simp only [g]; rw [this]⟩)
  intro x
  rw [Finset.prod_singleton, one_mul]
  simp only [g]
  rw [lintegral_indicator_one (hmeas (x s₁))]
  have : {z : Sph d | r < |ip (x s₁) z|} = {z | r < |ip z (x s₁)|} := by
    ext z; simp [ip_comm (x s₁) z]
  rw [this]; exact hB (x s₁)

lemma tail_real (d : ℕ) (hd : 3 ≤ d) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (v : Sph d) :
    unifSphere d {z | r < |ip z v|} ≤
      ENNReal.ofReal (2 * (Real.exp (-(r ^ 2 * ((d : ℝ) - 1) / 2)) / r)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have h := abs_tail m (by omega) v r hr0 hr1
  have hsub : {z : Sph (m + 1) | r < |ip z v|} ⊆ {z | r ≤ |ip z v|} := fun z hz => by
    show r ≤ |ip z v|; exact le_of_lt hz
  refine (measure_mono hsub).trans (h.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  congr 4; push_cast; ring

end RGGThreshold.RBD

open Finset

namespace RGGThreshold.RBD

lemma abs_c_le {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    |centredAdj p H i j| ≤ centredAdj p H i j + 2 * p := by
  unfold centredAdj; split_ifs
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

lemma abs_c_le_one {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n))
    (i j : Fin n) : |centredAdj p H i j| ≤ 1 := by
  unfold centredAdj; split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma c_diag {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i : Fin n) : centredAdj p H i i = -p := by
  unfold centredAdj; rw [if_neg (H.loopless.irrefl i)]; ring

lemma abs_sum_erase_le {n : ℕ} (f : Fin n → ℝ) (S : Finset (Fin n)) (k : Fin n) :
    |∑ i ∈ S, f i| ≤ |∑ i ∈ S.erase k, f i| + |f k| := by
  by_cases hk : k ∈ S
  · rw [← Finset.add_sum_erase S f hk]
    have := abs_add_le (f k) (∑ i ∈ S.erase k, f i); linarith
  · rw [Finset.erase_eq_of_notMem hk]; have := abs_nonneg (f k); linarith

lemma tailSet_zero (n : ℕ) : tailSet n 0 = Finset.univ := by
  ext i; simp [tailSet]

theorem inEw_of_tails {n : ℕ} (p a b L : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : SimpleGraph (Fin n))
    (hL : L = Real.log n)
    (h3 : ∀ s : ℕ, s < n → ∀ s₁ : Fin n, |∑ i ∈ (tailSet n s).erase s₁, centredAdj p H s₁ i| ≤ a)
    (h4 : ∀ s : ℕ, s < n → ∀ s₁ s₂ : Fin n, s₁ ≠ s₂ →
      |∑ i ∈ ((tailSet n s).erase s₁).erase s₂, centredAdj p H s₁ i * centredAdj p H s₂ i| ≤ b)
    (n1 : a + p ≤ 27 * Real.sqrt (p * n * L))
    (n2 : b + 2 * p ≤ 27 * Real.sqrt (p ^ 2 * n * L))
    (n3 : a + p + 2 * p * n ≤ 3 * p * n)
    (n4 : b + 2 * p + 4 * p * (a + p) + 4 * p ^ 2 * n ≤ 9 * p ^ 2 * n) :
    InEw 27 n p H := by
  subst hL
  set c := centredAdj p H with hc

  have t3 : ∀ s : ℕ, s < n → ∀ s₁ : Fin n, |∑ i ∈ tailSet n s, c s₁ i| ≤ a + p := by
    intro s hs s₁
    have h1 := abs_sum_erase_le (fun i => c s₁ i) (tailSet n s) s₁
    rw [hc, c_diag, abs_neg, abs_of_nonneg hp0] at h1
    have := h3 s hs s₁
    linarith
  have t4 : ∀ s : ℕ, s < n → ∀ s₁ s₂ : Fin n, s₁ ≠ s₂ →
      |∑ i ∈ tailSet n s, c s₁ i * c s₂ i| ≤ b + 2 * p := by
    intro s hs s₁ s₂ hne
    have h1 := abs_sum_erase_le (fun i => c s₁ i * c s₂ i) (tailSet n s) s₁
    have h2 := abs_sum_erase_le (fun i => c s₁ i * c s₂ i) ((tailSet n s).erase s₁) s₂
    have e1 : |c s₁ s₁ * c s₂ s₁| ≤ p := by
      rw [abs_mul, hc, c_diag, abs_neg, abs_of_nonneg hp0]
      have := abs_c_le_one p hp0 hp1 H s₂ s₁
      nlinarith
    have e2 : |c s₁ s₂ * c s₂ s₂| ≤ p := by
      rw [abs_mul, hc, c_diag, abs_neg, abs_of_nonneg hp0]
      have := abs_c_le_one p hp0 hp1 H s₁ s₂
      nlinarith [abs_nonneg (centredAdj p H s₁ s₂)]
    have := h4 s hs s₁ s₂ hne
    linarith

  have r1 : ∀ s₁ : Fin n, ∑ i, |c s₁ i| ≤ 3 * p * n := by
    intro s₁
    have hn : 0 < n := Fin.pos s₁
    have := t3 0 hn s₁
    rw [tailSet_zero] at this
    calc ∑ i, |c s₁ i| ≤ ∑ i, (c s₁ i + 2 * p) :=
          Finset.sum_le_sum fun i _ => abs_c_le p hp0 hp1 H s₁ i
      _ = ∑ i, c s₁ i + 2 * p * n := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ (a + p) + 2 * p * n := by linarith [le_abs_self (∑ i, c s₁ i)]
      _ ≤ 3 * p * n := n3

  have r2 : ∀ s₁ s₂ : Fin n, s₁ ≠ s₂ → ∑ i, |c s₁ i| * |c s₂ i| ≤ 9 * p ^ 2 * n := by
    intro s₁ s₂ hne
    have hn : 0 < n := Fin.pos s₁
    have h12 := t4 0 hn s₁ s₂ hne
    have h1 := t3 0 hn s₁
    have h2 := t3 0 hn s₂
    rw [tailSet_zero] at h12 h1 h2
    calc ∑ i, |c s₁ i| * |c s₂ i| ≤ ∑ i, (c s₁ i + 2 * p) * (c s₂ i + 2 * p) := by
          apply Finset.sum_le_sum; intro i _
          exact mul_le_mul (abs_c_le p hp0 hp1 H s₁ i) (abs_c_le p hp0 hp1 H s₂ i)
            (abs_nonneg _) (le_trans (abs_nonneg _) (abs_c_le p hp0 hp1 H s₁ i))
      _ = ∑ i, c s₁ i * c s₂ i + 2 * p * ∑ i, c s₁ i + 2 * p * ∑ i, c s₂ i + 4 * p ^ 2 * n := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          rw [show (4 * p ^ 2 * (n:ℝ)) = ∑ _i : Fin n, 4 * p ^ 2 by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring]
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _; ring
      _ ≤ (b + 2 * p) + 2 * p * (a + p) + 2 * p * (a + p) + 4 * p ^ 2 * n := by
          have := le_abs_self (∑ i, c s₁ i * c s₂ i)
          have := le_abs_self (∑ i, c s₁ i)
          have := le_abs_self (∑ i, c s₂ i)
          nlinarith
      _ ≤ 9 * p ^ 2 * n := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s₁; have := r1 s₁; nlinarith
  · intro s₁ s₂ hne; have := r2 s₁ s₂ hne; nlinarith [sq_nonneg p]
  · intro s hs s₁; exact (t3 s hs s₁).trans n1
  · intro s hs s₁ s₂ hne; exact (t4 s hs s₁ s₂ hne).trans n2
  · intro s
    have hpn : 0 ≤ 9 * p ^ 2 * n := by positivity
    calc ∑ i, ∑ j, (if s < i ∧ i < j then |c s i * c s j * c i j| else 0)
        ≤ ∑ i, (if s < i then |c s i| * (9 * p ^ 2 * n) else 0) := by
          apply Finset.sum_le_sum; intro i _
          by_cases hsi : s < i
          · rw [if_pos hsi]
            have hne : i ≠ s := (ne_of_lt hsi).symm
            calc ∑ j, (if s < i ∧ i < j then |c s i * c s j * c i j| else 0)
                ≤ ∑ j, |c s i| * (|c i j| * |c s j|) := by
                  apply Finset.sum_le_sum; intro j _
                  split_ifs
                  · rw [abs_mul, abs_mul]; nlinarith [abs_nonneg (c s i), abs_nonneg (c s j),
                      abs_nonneg (c i j)]
                  · positivity
              _ = |c s i| * ∑ j, |c i j| * |c s j| := by rw [Finset.mul_sum]
              _ ≤ |c s i| * (9 * p ^ 2 * n) :=
                  mul_le_mul_of_nonneg_left (r2 i s hne) (abs_nonneg _)
          · rw [if_neg hsi]
            apply le_of_eq; apply Finset.sum_eq_zero; intro j _
            rw [if_neg (fun h => hsi h.1)]
      _ ≤ ∑ i, |c s i| * (9 * p ^ 2 * n) := by
          apply Finset.sum_le_sum; intro i _
          split_ifs
          · exact le_rfl
          · positivity
      _ = (∑ i, |c s i|) * (9 * p ^ 2 * n) := by rw [Finset.sum_mul]
      _ ≤ (3 * p * n) * (9 * p ^ 2 * n) := mul_le_mul_of_nonneg_right (r1 s) hpn
      _ = 27 * p ^ 3 * n ^ 2 := by ring

end RGGThreshold.RBD

open MeasureTheory Set
open scoped ENNReal

namespace RGGThreshold.RBD
open RGGDetect

lemma centredAdj_rgg {n d : ℕ} (τ p : ℝ) (x : Config n d) (s₁ i : Fin n) (h : i ≠ s₁) :
    centredAdj p (rggGraph τ x) s₁ i = wt τ p (x s₁) (x i) := by
  unfold centredAdj wt
  by_cases hτ : τ ≤ ip (x s₁) (x i)
  · rw [if_pos (show (rggGraph τ x).Adj s₁ i from ⟨h.symm, hτ⟩), if_pos hτ]
  · rw [if_neg (show ¬ (rggGraph τ x).Adj s₁ i from fun hh => hτ hh.2), if_neg hτ]

lemma real_det (p n L S1 S2 : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hn : 0 < n) (hnL : 1 ≤ n * L)
    (hS1 : S1 = Real.sqrt (p * n * L)) (hS2 : S2 = Real.sqrt (p ^ 2 * n * L))
    (h1 : 81 * L ≤ p * n) (h2 : 144 * L ≤ p ^ 2 * n) :
    8 * S1 + p ≤ 27 * S1 ∧ 10 * S2 + 2 * p ≤ 27 * S2 ∧ 8 * S1 + p + 2 * p * n ≤ 3 * p * n ∧
      10 * S2 + 2 * p + 4 * p * (8 * S1 + p) + 4 * p ^ 2 * n ≤ 9 * p ^ 2 * n := by
  have hL0 : 0 ≤ L := by nlinarith
  have hpS1 : p ≤ S1 := by
    rw [hS1]; apply Real.le_sqrt_of_sq_le
    have : p ≤ n * L := le_trans hp1 hnL
    nlinarith
  have hpS2 : p ≤ S2 := by
    rw [hS2]; apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg p]
  have hS1n : 9 * S1 ≤ p * n := by
    have h9 : S1 ≤ p * n / 9 := by
      rw [hS1, Real.sqrt_le_left (by positivity)]
      have : p * n * L * 81 ≤ (p * n) * (p * n) := by nlinarith [mul_pos hp0 hn]
      nlinarith
    linarith
  have hS2n : 12 * S2 ≤ p ^ 2 * n := by
    have h12 : S2 ≤ p ^ 2 * n / 12 := by
      rw [hS2, Real.sqrt_le_left (by positivity)]
      have hp2n : 0 < p ^ 2 * n := by positivity
      have : p ^ 2 * n * L * 144 ≤ (p ^ 2 * n) * (p ^ 2 * n) := by nlinarith
      nlinarith
    linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have : 4 * p * (8 * S1 + p) ≤ 4 * p ^ 2 * n := by nlinarith
  linarith

lemma real_lam3 (p n L S1 : ℝ) (hp0 : 0 < p) (hn : 0 < n) (hL0 : 0 ≤ L)
    (hS1 : S1 = Real.sqrt (p * n * L)) (h4 : 4 * L ≤ p * n) :
    0 ≤ 2 * S1 / (p * n) ∧ 2 * S1 / (p * n) ≤ 1 ∧
      -(2 * S1 / (p * n) * (8 * S1)) + 2 * (2 * S1 / (p * n)) ^ 2 * p * n = -(8 * L) := by
  have hpn : 0 < p * n := mul_pos hp0 hn
  have hS0 : 0 ≤ S1 := by rw [hS1]; exact Real.sqrt_nonneg _
  have hSq : S1 ^ 2 = p * n * L := by rw [hS1, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hpn]
    have : (2 * S1) ^ 2 ≤ (p * n) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (2 * S1 - p * n), sq_nonneg (2 * S1 + p * n)]
  · have e1 : 2 * S1 / (p * n) * (8 * S1) = 16 * L := by
      rw [div_mul_eq_mul_div, div_eq_iff hpn.ne']; linear_combination 16 * hSq
    have e2 : (2 * S1 / (p * n)) ^ 2 = 4 * L / (p * n) := by
      rw [div_pow, mul_pow, hSq, div_eq_div_iff (by positivity) hpn.ne']; ring
    rw [e1, e2]; field_simp; ring

lemma real_lam4 (p n L S2 : ℝ) (hp0 : 0 < p) (hn : 0 < n) (hL0 : 0 ≤ L)
    (hS2 : S2 = Real.sqrt (p ^ 2 * n * L)) (h4 : L ≤ p ^ 2 * n) :
    0 ≤ S2 / (p ^ 2 * n) ∧ S2 / (p ^ 2 * n) ≤ 1 ∧
      -(S2 / (p ^ 2 * n) * (10 * S2)) + 5 * (S2 / (p ^ 2 * n)) ^ 2 * p ^ 2 * n = -(5 * L) := by
  have hpn : 0 < p ^ 2 * n := by positivity
  have hS0 : 0 ≤ S2 := by rw [hS2]; exact Real.sqrt_nonneg _
  have hSq : S2 ^ 2 = p ^ 2 * n * L := by rw [hS2, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hpn]
    have : S2 ^ 2 ≤ (p ^ 2 * n) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (S2 - p ^ 2 * n), sq_nonneg (S2 + p ^ 2 * n)]
  · have e1 : S2 / (p ^ 2 * n) * (10 * S2) = 10 * L := by
      rw [div_mul_eq_mul_div, div_eq_iff hpn.ne']; linear_combination 10 * hSq
    have e2 : (S2 / (p ^ 2 * n)) ^ 2 = L / (p ^ 2 * n) := by
      rw [div_pow, hSq, div_eq_div_iff (by positivity) hpn.ne']; ring
    rw [e1, e2]; field_simp; ring

lemma tail_num (X d : ℝ) (hX : 2 ≤ X) (hd : X ^ 3 ≤ d) :
    2 * (Real.exp (-((1 / X) ^ 2 * (d - 1) / 2)) / (1 / X)) ≤ 2 * 2949120 / X ^ 5 := by
  have hX0 : 0 < X := by linarith
  have hd1 : X ^ 3 / 2 ≤ d - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hX 3]
  have hexp : (1 / X) ^ 2 * (d - 1) / 2 ≥ X / 4 := by
    have e : (1 / X) ^ 2 * (d - 1) / 2 = (d - 1) / (2 * X ^ 2) := by field_simp
    rw [e, ge_iff_le, le_div_iff₀ (by positivity)]
    nlinarith [pow_pos hX0 2]
  have h6 := Real.pow_div_factorial_le_exp (X / 4) (by positivity) 6
  have hfact : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hfact] at h6
  have hE : X ^ 6 ≤ 2949120 * Real.exp (X / 4) := by
    have : (X / 4) ^ 6 = X ^ 6 / 4096 := by ring
    rw [this] at h6
    have := (div_le_iff₀ (by norm_num : (0:ℝ) < 720)).1 h6
    nlinarith
  have hpos := Real.exp_pos (X / 4)
  calc 2 * (Real.exp (-((1 / X) ^ 2 * (d - 1) / 2)) / (1 / X))
      ≤ 2 * (Real.exp (-(X / 4)) / (1 / X)) := by
        gcongr
    _ = 2 * X / Real.exp (X / 4) := by rw [Real.exp_neg]; field_simp
    _ ≤ 2 * 2949120 / X ^ 5 := by
        rw [div_le_div_iff₀ hpos (by positivity)]
        have : X * X ^ 5 = X ^ 6 := by ring
        nlinarith

lemma ev3 (n d : ℕ) (hd1 : 1 ≤ d) (τ p S1 lam3 L : ℝ) (hτ : capProb d τ = p) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hn0 : (0 : ℝ) < n) (hLdef : L = Real.log n) (l3a : 0 ≤ lam3) (l3b : lam3 ≤ 1)
    (l3c : -(lam3 * (8 * S1)) + 2 * lam3 ^ 2 * p * n = -(8 * L)) (q : Fin n × Fin n) :
    (prior n d).real {x | 8 * S1 ≤ |∑ i ∈ (tailSet n q.1).erase q.2, wt τ p (x q.2) (x i)|} ≤
      2 / (n : ℝ) ^ 8 := by
  have e8 : Real.exp (-(8 * L)) = 1 / (n : ℝ) ^ 8 := by
    rw [Real.exp_neg, show (8 : ℝ) * L = ((8 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul,
      hLdef, Real.exp_log hn0, one_div]
  have hT : q.2 ∉ (tailSet n q.1).erase q.2 := Finset.notMem_erase _ _
  have h := bound3 n d hd1 τ p hτ hp1 q.2 _ hT (8 * S1) lam3 l3a l3b
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine h.trans ?_
  rw [show (2 / (n:ℝ) ^ 8) = 2 * (1 / (n:ℝ) ^ 8) by ring, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ← e8, ← l3c]
  gcongr
  have hc : (((tailSet n q.1).erase q.2).card : ℝ) ≤ n := by
    have := Finset.card_le_univ ((tailSet n q.1).erase q.2)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  exact_mod_cast hc

lemma ev4 (n d : ℕ) (hd1 : 1 ≤ d) (τ p S2 lam4 L r M : ℝ) (hτ : capProb d τ = p) (hp0 : 0 < p)
    (hp1 : p ≤ 1) (hn0 : (0 : ℝ) < n) (hLdef : L = Real.log n) (l4a : 0 ≤ lam4) (l4b : lam4 ≤ 1)
    (l4c : -(lam4 * (10 * S2)) + 5 * lam4 ^ 2 * p ^ 2 * n = -(5 * L)) (hlamM : lam4 * M * n ≤ 1)
    (hM0 : 0 ≤ M) (hMr : ∀ y₁ y₂ : Sph d, |ip y₁ y₂| ≤ r → |mu11 d τ y₁ y₂ - p ^ 2| ≤ M)
    (hMp : M ≤ p ^ 2) (q : Fin n × Fin n × Fin n) :
    (prior n d).real {x | q.2.1 ≠ q.2.2 ∧ |ip (x q.2.1) (x q.2.2)| ≤ r ∧
      10 * S2 ≤ |∑ i ∈ ((tailSet n q.1).erase q.2.1).erase q.2.2,
        wt τ p (x q.2.1) (x i) * wt τ p (x q.2.2) (x i)|} ≤ 6 / (n : ℝ) ^ 5 := by
  by_cases hq : q.2.1 = q.2.2
  · have : {x : Config n d | q.2.1 ≠ q.2.2 ∧ |ip (x q.2.1) (x q.2.2)| ≤ r ∧
        10 * S2 ≤ |∑ i ∈ ((tailSet n q.1).erase q.2.1).erase q.2.2,
          wt τ p (x q.2.1) (x i) * wt τ p (x q.2.2) (x i)|} = ∅ := by
      ext x; simp [hq]
    rw [this, measureReal_empty]; positivity
  have e5 : Real.exp (-(5 * L)) = 1 / (n : ℝ) ^ 5 := by
    rw [Real.exp_neg, show (5 : ℝ) * L = ((5 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul,
      hLdef, Real.exp_log hn0, one_div]
  have h1 : q.2.1 ∉ ((tailSet n q.1).erase q.2.1).erase q.2.2 := by
    simp [Finset.mem_erase]
  have h2 : q.2.2 ∉ ((tailSet n q.1).erase q.2.1).erase q.2.2 := Finset.notMem_erase _ _
  have h := bound4 n d hd1 τ p hτ hp1 q.2.1 q.2.2 _ h1 h2 (10 * S2) lam4 r M l4a l4b hMr hMp
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  refine le_trans (measure_mono ?_) (h.trans ?_)
  · intro x hx; exact hx.2
  have hc : ((((tailSet n q.1).erase q.2.1).erase q.2.2).card : ℝ) ≤ n := by
    have := Finset.card_le_univ (((tailSet n q.1).erase q.2.1).erase q.2.2)
    rw [Fintype.card_fin] at this; exact_mod_cast this
  have hexp : -(lam4 * (10 * S2)) + (lam4 * M + 5 * lam4 ^ 2 * p ^ 2) *
      ((((tailSet n q.1).erase q.2.1).erase q.2.2).card : ℝ) ≤ -(5 * L) + 1 := by
    have : (lam4 * M + 5 * lam4 ^ 2 * p ^ 2) *
        ((((tailSet n q.1).erase q.2.1).erase q.2.2).card : ℝ) ≤
        (lam4 * M + 5 * lam4 ^ 2 * p ^ 2) * n :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    have e : (lam4 * M + 5 * lam4 ^ 2 * p ^ 2) * n = lam4 * M * n + 5 * lam4 ^ 2 * p ^ 2 * n := by
      ring
    linarith
  have h3 : 2 * Real.exp (-(5 * L) + 1) ≤ 6 / (n : ℝ) ^ 5 := by
    rw [Real.exp_add, e5]
    have := Real.exp_one_lt_d9
    have hn5 : 0 < 1 / (n : ℝ) ^ 5 := by positivity
    rw [show 6 / (n:ℝ) ^ 5 = 6 * (1 / (n:ℝ) ^ 5) by ring]
    nlinarith
  calc 2 * ENNReal.ofReal (Real.exp (-(lam4 * (10 * S2)) + (lam4 * M + 5 * lam4 ^ 2 * p ^ 2) *
        ((((tailSet n q.1).erase q.2.1).erase q.2.2).card : ℝ)))
      ≤ 2 * ENNReal.ofReal (Real.exp (-(5 * L) + 1)) := by gcongr
    _ = ENNReal.ofReal (2 * Real.exp (-(5 * L) + 1)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (6 / (n : ℝ) ^ 5) := ENNReal.ofReal_le_ofReal h3

lemma evR (n d : ℕ) (hd1 : 1 ≤ d) (r TB : ℝ) (hTB0 : 0 ≤ TB)
    (htail : ∀ v : Sph d, unifSphere d {z | r < |ip z v|} ≤ ENNReal.ofReal TB)
    (q : Fin n × Fin n) :
    (prior n d).real {x | q.1 ≠ q.2 ∧ r < |ip (x q.1) (x q.2)|} ≤ TB := by
  by_cases hq : q.1 = q.2
  · have : {x : Config n d | q.1 ≠ q.2 ∧ r < |ip (x q.1) (x q.2)|} = ∅ := by
      ext x; simp [hq]
    rw [this, measureReal_empty]; exact hTB0
  · apply ENNReal.toReal_le_of_le_ofReal hTB0
    refine le_trans (measure_mono ?_) (bound_rho n d hd1 q.1 q.2 hq r _ htail)
    intro x hx; exact hx.2

lemma incl (n d : ℕ) (τ p L S1 S2 r : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hLdef : L = Real.log n)
    (n1 : 8 * S1 + p ≤ 27 * Real.sqrt (p * n * L))
    (n2 : 10 * S2 + 2 * p ≤ 27 * Real.sqrt (p ^ 2 * n * L))
    (n3 : 8 * S1 + p + 2 * p * n ≤ 3 * p * n)
    (n4 : 10 * S2 + 2 * p + 4 * p * (8 * S1 + p) + 4 * p ^ 2 * n ≤ 9 * p ^ 2 * n)
    (x : Config n d)
    (c3 : ∀ q : Fin n × Fin n,
      ¬ 8 * S1 ≤ |∑ i ∈ (tailSet n q.1).erase q.2, wt τ p (x q.2) (x i)|)
    (cR : ∀ q : Fin n × Fin n, ¬ (q.1 ≠ q.2 ∧ r < |ip (x q.1) (x q.2)|))
    (c4 : ∀ q : Fin n × Fin n × Fin n, ¬ (q.2.1 ≠ q.2.2 ∧ |ip (x q.2.1) (x q.2.2)| ≤ r ∧
      10 * S2 ≤ |∑ i ∈ ((tailSet n q.1).erase q.2.1).erase q.2.2,
        wt τ p (x q.2.1) (x i) * wt τ p (x q.2.2) (x i)|)) :
    InEw 27 n p (rggGraph τ x) := by
  refine inEw_of_tails p (8 * S1) (10 * S2) L hp0.le hp1 (rggGraph τ x) hLdef ?_ ?_ n1 n2 n3 n4
  · intro s hs s₁
    have := c3 (⟨s, hs⟩, s₁)
    rw [not_le] at this
    rw [Finset.sum_congr rfl (fun i hi => centredAdj_rgg τ p x s₁ i (Finset.ne_of_mem_erase hi))]
    exact this.le
  · intro s hs s₁ s₂ hne
    have hR' := cR (s₁, s₂)
    have hr : |ip (x s₁) (x s₂)| ≤ r := by
      by_contra hc; exact hR' ⟨hne, lt_of_not_ge hc⟩
    have h4 := c4 (⟨s, hs⟩, s₁, s₂)
    have : ¬ 10 * S2 ≤ |∑ i ∈ ((tailSet n s).erase s₁).erase s₂,
        wt τ p (x s₁) (x i) * wt τ p (x s₂) (x i)| := fun hc => h4 ⟨hne, hr, hc⟩
    rw [not_le] at this
    rw [Finset.sum_congr rfl (fun i hi => by
      rw [centredAdj_rgg τ p x s₁ i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)),
        centredAdj_rgg τ p x s₂ i (Finset.ne_of_mem_erase hi)])]
    exact this.le

lemma core (n d : ℕ) (hd1 : 1 ≤ d) (τ p L S1 S2 r M TB lam3 lam4 : ℝ) (hτ : capProb d τ = p)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hn0 : (0 : ℝ) < n) (hLdef : L = Real.log n)
    (l3a : 0 ≤ lam3) (l3b : lam3 ≤ 1) (l3c : -(lam3 * (8 * S1)) + 2 * lam3 ^ 2 * p * n = -(8 * L))
    (l4a : 0 ≤ lam4) (l4b : lam4 ≤ 1)
    (l4c : -(lam4 * (10 * S2)) + 5 * lam4 ^ 2 * p ^ 2 * n = -(5 * L)) (hlamM : lam4 * M * n ≤ 1)
    (hM0 : 0 ≤ M) (hMr : ∀ y₁ y₂ : Sph d, |ip y₁ y₂| ≤ r → |mu11 d τ y₁ y₂ - p ^ 2| ≤ M)
    (hMp : M ≤ p ^ 2) (hTB0 : 0 ≤ TB)
    (htail : ∀ v : Sph d, unifSphere d {z | r < |ip z v|} ≤ ENNReal.ofReal TB)
    (n1 : 8 * S1 + p ≤ 27 * Real.sqrt (p * n * L))
    (n2 : 10 * S2 + 2 * p ≤ 27 * Real.sqrt (p ^ 2 * n * L))
    (n3 : 8 * S1 + p + 2 * p * n ≤ 3 * p * n)
    (n4 : 10 * S2 + 2 * p + 4 * p * (8 * S1 + p) + 4 * p ^ 2 * n ≤ 9 * p ^ 2 * n) :
    (prior n d).real {x | ¬ InEw 27 n p (rggGraph τ x)} ≤
      (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 8) + (n : ℝ) ^ 2 * TB + (n : ℝ) ^ 3 * (6 / (n : ℝ) ^ 5) := by
  have := unifSphere_prob d hd1
  have hprior : IsProbabilityMeasure (prior n d) := by unfold prior; infer_instance
  let B3 : Fin n × Fin n → Set (Config n d) := fun q =>
    {x | 8 * S1 ≤ |∑ i ∈ (tailSet n q.1).erase q.2, wt τ p (x q.2) (x i)|}
  let R : Fin n × Fin n → Set (Config n d) := fun q =>
    {x | q.1 ≠ q.2 ∧ r < |ip (x q.1) (x q.2)|}
  let B4 : Fin n × Fin n × Fin n → Set (Config n d) := fun q =>
    {x | q.2.1 ≠ q.2.2 ∧ |ip (x q.2.1) (x q.2.2)| ≤ r ∧
      10 * S2 ≤ |∑ i ∈ ((tailSet n q.1).erase q.2.1).erase q.2.2,
        wt τ p (x q.2.1) (x i) * wt τ p (x q.2.2) (x i)|}
  have hsub : {x : Config n d | ¬ InEw 27 n p (rggGraph τ x)} ⊆
      ((⋃ q, B3 q) ∪ (⋃ q, R q)) ∪ ⋃ q, B4 q := by
    intro x hx
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hcon
    exact hx (incl n d τ p L S1 S2 r hp0 hp1 hLdef n1 n2 n3 n4 x hcon.1.1 hcon.1.2 hcon.2)
  calc (prior n d).real {x | ¬ InEw 27 n p (rggGraph τ x)}
      ≤ (prior n d).real (((⋃ q, B3 q) ∪ (⋃ q, R q)) ∪ ⋃ q, B4 q) := measureReal_mono hsub
    _ ≤ (prior n d).real (⋃ q, B3 q) + (prior n d).real (⋃ q, R q) +
        (prior n d).real (⋃ q, B4 q) := by
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        exact measureReal_union_le _ _
    _ ≤ (∑ q : Fin n × Fin n, (prior n d).real (B3 q)) +
        (∑ q : Fin n × Fin n, (prior n d).real (R q)) +
        (∑ q : Fin n × Fin n × Fin n, (prior n d).real (B4 q)) := by
        gcongr
        · exact measureReal_iUnion_fintype_le _
        · exact measureReal_iUnion_fintype_le _
        · exact measureReal_iUnion_fintype_le _
    _ ≤ (∑ _q : Fin n × Fin n, 2 / (n : ℝ) ^ 8) + (∑ _q : Fin n × Fin n, TB) +
        (∑ _q : Fin n × Fin n × Fin n, 6 / (n : ℝ) ^ 5) := by
        gcongr with q _ q _ q _
        · exact ev3 n d hd1 τ p S1 lam3 L hτ hp0 hp1 hn0 hLdef l3a l3b l3c q
        · exact evR n d hd1 r TB hTB0 htail q
        · exact ev4 n d hd1 τ p S2 lam4 L r M hτ hp0 hp1 hn0 hLdef l4a l4b l4c hlamM hM0 hMr hMp q
    _ = (n : ℝ) ^ 2 * (2 / (n : ℝ) ^ 8) + (n : ℝ) ^ 2 * TB + (n : ℝ) ^ 3 * (6 / (n : ℝ) ^ 5) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

lemma final_arith (n C₀ TB η : ℝ) (hn1 : 1 ≤ n) (hη : 0 < η) (hC : 0 ≤ C₀)
    (hTB : TB ≤ 2 * C₀ / n ^ 4) (hN : (8 + 2 * C₀) / η ≤ n) :
    n ^ 2 * (2 / n ^ 8) + n ^ 2 * TB + n ^ 3 * (6 / n ^ 5) ≤ η := by
  have hn0 : 0 < n := by linarith
  have a1 : n ^ 2 * (2 / n ^ 8) ≤ 2 / n := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn0]
    have : n ^ 3 ≤ n ^ 8 := pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith [pow_pos hn0 3]
  have a2 : n ^ 2 * TB ≤ 2 * C₀ / n := by
    calc n ^ 2 * TB ≤ n ^ 2 * (2 * C₀ / n ^ 4) := mul_le_mul_of_nonneg_left hTB (by positivity)
      _ = 2 * C₀ / n ^ 2 := by field_simp
      _ ≤ 2 * C₀ / n := by
          apply div_le_div_of_nonneg_left (by positivity) hn0; nlinarith
  have a3 : n ^ 3 * (6 / n ^ 5) ≤ 6 / n := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn0]
    have : n ^ 4 ≤ n ^ 5 := pow_le_pow_right₀ hn1 (by norm_num)
    nlinarith [pow_pos hn0 4]
  have e : 2 / n + 2 * C₀ / n + 6 / n = (8 + 2 * C₀) / n := by ring
  have h : (8 + 2 * C₀) / n ≤ η := by
    rw [div_le_iff₀ hn0]
    rw [div_le_iff₀ hη] at hN
    linarith
  linarith

lemma setup (n : ℕ) (hn : (2 * 10 ^ 6 : ℝ) ^ 5 ≤ n) (p : ℝ) (hp1 : (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p)
    (d : ℕ) (hd : (n : ℝ) ^ (12 / 5 : ℝ) ≤ d) :
    ∃ Y : ℝ, 2 * 10 ^ 6 ≤ Y ∧ Y ^ 5 = n ∧ 1 / Y ≤ p ∧ Y ^ 12 ≤ d := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨(n : ℝ) ^ (1 / 5 : ℝ), ?_, ?_, ?_, ?_⟩
  · calc (2 * 10 ^ 6 : ℝ) = ((2 * 10 ^ 6 : ℝ) ^ 5) ^ (1 / 5 : ℝ) := by
          rw [show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
      _ ≤ (n : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hn (by norm_num)
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  · have : (n : ℝ) ^ (-(1 / 5 : ℝ)) = 1 / (n : ℝ) ^ (1 / 5 : ℝ) := by
      rw [Real.rpow_neg hn0.le, inv_eq_one_div]
    rw [this] at hp1; exact hp1
  · have : (n : ℝ) ^ (12 / 5 : ℝ) = ((n : ℝ) ^ (1 / 5 : ℝ)) ^ 12 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    rw [this] at hd; exact hd

lemma log_bound (Y n : ℝ) (hY : 2 * 10 ^ 6 ≤ Y) (hY5 : Y ^ 5 = n) :
    125 * Real.log n ≤ Y ∧ 1 ≤ Real.log n := by
  have hY0 : 0 < Y := by linarith
  have hn0 : 0 < n := by rw [← hY5]; positivity
  have hLY : Real.log n = 5 * Real.log Y := by rw [← hY5, Real.log_pow]; norm_num
  have h1 : Real.log Y = 2 * Real.log (Real.sqrt Y) := by
    rw [Real.log_sqrt hY0.le]; ring
  have h2 : Real.log (Real.sqrt Y) ≤ Real.sqrt Y - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hY0)
  have h3 : 1250 ≤ Real.sqrt Y := by
    rw [show (1250 : ℝ) = Real.sqrt (1250 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h4 : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
  refine ⟨by nlinarith, ?_⟩
  rw [Real.le_log_iff_exp_le hn0]
  have := Real.exp_one_lt_d9
  have : (3 : ℝ) ≤ n := by
    rw [← hY5]
    have h1 : (1 : ℝ) ≤ Y ^ 4 := one_le_pow₀ (by linarith)
    have h5 : Y ^ 5 = Y ^ 4 * Y := by ring
    nlinarith
  linarith

lemma lamM_bound (p n L Y S2 : ℝ) (hY : 1 ≤ Y) (hY5 : Y ^ 5 = n) (hpY : 1 / Y ≤ p) (hp0 : 0 < p)
    (hL : 25 * L ≤ Y) (hL0 : 0 ≤ L) (hS2 : S2 = Real.sqrt (p ^ 2 * n * L)) :
    S2 / (p ^ 2 * n) * (5 / Y ^ 4) * n ≤ 1 := by
  have hY0 : 0 < Y := by linarith
  have hn0 : 0 < n := by rw [← hY5]; positivity
  have hS2sq : S2 ^ 2 = p ^ 2 * n * L := by rw [hS2, Real.sq_sqrt (by positivity)]
  have hS20 : 0 ≤ S2 := by rw [hS2]; exact Real.sqrt_nonneg _
  have e : S2 / (p ^ 2 * n) * (5 / Y ^ 4) * n = 5 * S2 / (p ^ 2 * Y ^ 4) := by
    field_simp
  rw [e, div_le_one (by positivity)]
  have hp2' : 1 ≤ p ^ 2 * Y ^ 2 := by
    have : 1 ≤ p * Y := by rw [div_le_iff₀ hY0] at hpY; linarith
    nlinarith
  have h25 : 25 * (Y ^ 5 * L) ≤ p ^ 2 * Y ^ 8 := by
    calc 25 * (Y ^ 5 * L) = Y ^ 5 * (25 * L) := by ring
      _ ≤ Y ^ 5 * Y := mul_le_mul_of_nonneg_left hL (by positivity)
      _ = 1 * Y ^ 6 := by ring
      _ ≤ (p ^ 2 * Y ^ 2) * Y ^ 6 := mul_le_mul_of_nonneg_right hp2' (by positivity)
      _ = p ^ 2 * Y ^ 8 := by ring
  have hsq : (5 * S2) ^ 2 ≤ (p ^ 2 * Y ^ 4) ^ 2 := by
    rw [mul_pow, hS2sq, ← hY5]
    calc (5:ℝ) ^ 2 * (p ^ 2 * Y ^ 5 * L) = p ^ 2 * (25 * (Y ^ 5 * L)) := by ring
      _ ≤ p ^ 2 * (p ^ 2 * Y ^ 8) := mul_le_mul_of_nonneg_left h25 (sq_nonneg p)
      _ = (p ^ 2 * Y ^ 4) ^ 2 := by ring
  have hpos : 0 ≤ p ^ 2 * Y ^ 4 := by positivity
  nlinarith [sq_nonneg (5 * S2 - p ^ 2 * Y ^ 4), sq_nonneg (5 * S2 + p ^ 2 * Y ^ 4)]

lemma Mp_bound (p Y : ℝ) (hY : 4 ≤ Y) (hpY : 1 / Y ≤ p) : 5 / Y ^ 4 ≤ p ^ 2 := by
  have hY0 : 0 < Y := by linarith
  have : 1 / Y ^ 2 ≤ p ^ 2 := by
    rw [show 1 / Y ^ 2 = (1 / Y) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hpY 2
  refine le_trans ?_ this
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h16 : 16 ≤ Y ^ 2 := by nlinarith
  have e : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
  rw [e]; nlinarith [pow_pos hY0 2]

theorem main_E_typ : ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → ∀ τ : ℝ, RGGDetect.capProb d τ = p →
    (RGGDetect.prior n d).real {x | ¬ InEw K n p (RGGDetect.rggGraph τ x)} ≤ η := by
  refine ⟨27, by norm_num, fun η hη => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max ((2 * 10 ^ 6 : ℝ) ^ 5) ((8 + 2 * 2949120) / η))
  refine ⟨N, fun n hn p hp1 hp2 d hd τ hτ => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (2 * 10 ^ 6 : ℝ) ^ 5 ≤ n := le_trans (le_max_left _ _) (hN.trans hnN)
  have hN2 : (8 + 2 * 2949120) / η ≤ n := le_trans (le_max_right _ _) (hN.trans hnN)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hN1
  obtain ⟨Y, hYbig, hY5, hpY, hdY⟩ := setup n hN1 p hp1 d hd
  have hY0 : 0 < Y := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hpY
  have hp1' : p ≤ 1 := by linarith
  obtain ⟨hL, hL1⟩ := log_bound Y n hYbig hY5
  set L := Real.log n with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hpn : Y ^ 4 ≤ p * n := by
    rw [← hY5]
    calc Y ^ 4 = 1 / Y * Y ^ 5 := by field_simp
      _ ≤ p * Y ^ 5 := mul_le_mul_of_nonneg_right hpY (by positivity)
  have hp2n : Y ^ 3 ≤ p ^ 2 * n := by
    rw [← hY5]
    have : 1 / Y ^ 2 ≤ p ^ 2 := by
      rw [show 1 / Y ^ 2 = (1 / Y) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hpY 2
    calc Y ^ 3 = 1 / Y ^ 2 * Y ^ 5 := by field_simp
      _ ≤ p ^ 2 * Y ^ 5 := mul_le_mul_of_nonneg_right this (by positivity)
  have hY3 : 2 * Y ≤ Y ^ 3 := by
    have : 2 ≤ Y ^ 2 := by nlinarith only [hYbig]
    have e : Y ^ 3 = Y ^ 2 * Y := by ring
    rw [e]; nlinarith only [this, hY0]
  have hY4 : Y ^ 3 ≤ Y ^ 4 := by
    have : Y ^ 4 = Y ^ 3 * Y := by ring
    rw [this]; nlinarith only [pow_pos hY0 3, hYbig]
  have hd3 : 3 ≤ d := by
    have h12 : (3 : ℝ) ≤ Y ^ 12 := by
      have h11 : (1 : ℝ) ≤ Y ^ 11 := one_le_pow₀ (by linarith)
      have e : Y ^ 12 = Y ^ 11 * Y := by ring
      rw [e]; nlinarith only [h11, hYbig]
    have : (3 : ℝ) ≤ d := le_trans h12 hdY
    exact_mod_cast this
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hτ0 : 0 ≤ τ := (tau_pos d hd1 τ (by rw [hτ]; linarith)).le

  have hX2 : 2 ≤ Y ^ 4 := by
    have h3 : (1 : ℝ) ≤ Y ^ 3 := one_le_pow₀ (by linarith)
    have e : Y ^ 4 = Y ^ 3 * Y := by ring
    rw [e]; nlinarith only [h3, hYbig]
  have hX0 : 0 < Y ^ 4 := by positivity
  have hr0 : 0 < 1 / Y ^ 4 := by positivity
  have hr1 : 1 / Y ^ 4 < 1 := by rw [div_lt_one hX0]; linarith
  have hX3 : (Y ^ 4) ^ 3 ≤ d := by rw [← pow_mul]; exact hdY
  have hTB1 := tail_num (Y ^ 4) d hX2 hX3
  set TB := 2 * (Real.exp (-((1 / Y ^ 4) ^ 2 * ((d : ℝ) - 1) / 2)) / (1 / Y ^ 4)) with hTB
  have hTB0 : 0 ≤ TB := by positivity
  have hX4 : 2 * 2949120 ≤ (Y ^ 4) ^ 4 := by
    have : (2 * 10 ^ 6 : ℝ) ^ 16 ≤ Y ^ 16 := pow_le_pow_left₀ (by norm_num) hYbig 16
    rw [← pow_mul]; norm_num at this ⊢; linarith only [this]
  have hTB2 : TB ≤ 1 / Y ^ 4 := by
    refine hTB1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hX0]
    have : (Y ^ 4) ^ 5 = (Y ^ 4) ^ 4 * Y ^ 4 := by ring
    rw [this]; nlinarith only [hX4, hX0]
  have htail : ∀ v : Sph d, unifSphere d {z | 1 / Y ^ 4 < |ip z v|} ≤ ENNReal.ofReal TB :=
    fun v => tail_real d hd3 (1 / Y ^ 4) hr0 hr1 v
  have hMr : ∀ y₁ y₂ : Sph d, |ip y₁ y₂| ≤ 1 / Y ^ 4 →
      |mu11 d τ y₁ y₂ - p ^ 2| ≤ 5 / Y ^ 4 := by
    intro y₁ y₂ hy
    have h := mu11_approx d hd2 τ hτ0 (1 / Y ^ 4) hr1 y₁ y₂ hy
    rw [hτ] at h
    have h2 : (unifSphere d).real {x | 1 / Y ^ 4 < |ip x (ePt d 0 (by omega))|} ≤ TB :=
      ENNReal.toReal_le_of_le_ofReal hTB0 (htail _)
    have e : 5 / Y ^ 4 = 4 * (1 / Y ^ 4) + 1 / Y ^ 4 := by ring
    linarith only [h, h2, hTB2, e]
  have hMp := Mp_bound p Y (by linarith) hpY

  set S1 := Real.sqrt (p * n * L) with hS1
  set S2 := Real.sqrt (p ^ 2 * n * L) with hS2
  obtain ⟨l3a, l3b, l3c⟩ := real_lam3 p n L S1 hp0 hn0 hL0 hS1
    (by linarith only [hL, hY3, hY4, hpn, hL0, hY0])
  obtain ⟨l4a, l4b, l4c⟩ := real_lam4 p n L S2 hp0 hn0 hL0 hS2
    (by linarith only [hL, hY3, hp2n, hL0, hY0])
  have hlamM := lamM_bound p n L Y S2 (by linarith only [hYbig]) hY5 hpY hp0
    (by linarith only [hL, hL0]) hL0 hS2
  have hn1 : (1 : ℝ) ≤ n := le_trans (by norm_num) hN1
  have hnL : 1 ≤ (n : ℝ) * L := one_le_mul_of_one_le_of_one_le hn1 hL1
  obtain ⟨n1, n2, n3, n4⟩ := real_det p n L S1 S2 hp0 hp1' hn0 hnL hS1 hS2
    (by linarith only [hL, hY3, hY4, hpn, hL0, hY0]) (by linarith only [hL, hY3, hp2n, hL0, hY0])
  have hcore := core n d hd1 τ p L S1 S2 (1 / Y ^ 4) (5 / Y ^ 4) TB _ _ hτ hp0 hp1' hn0 hLdef
    l3a l3b l3c l4a l4b l4c hlamM (by positivity) hMr hMp hTB0 htail n1 n2 n3 n4
  refine hcore.trans (final_arith n 2949120 TB η hn1 hη (by norm_num) ?_ hN2)
  have hXn : (Y ^ 4) ^ 5 = (n : ℝ) ^ 4 := by rw [← hY5, ← pow_mul, ← pow_mul]
  rw [← hXn]; exact hTB1

end RGGThreshold.RBD

theorem solution : ∃ K : ℝ, 0 < K ∧ ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ p : ℝ, (n : ℝ) ^ (-(1 / 5 : ℝ)) ≤ p → p ≤ 1 / 3 →
    ∀ d : ℕ, (n : ℝ) ^ (12 / 5 : ℝ) ≤ d → ∀ τ : ℝ, RGGDetect.capProb d τ = p →
    (RGGDetect.prior n d).real {x | ¬ RGGThreshold.InEw K n p (RGGDetect.rggGraph τ x)} ≤ η :=
  RGGThreshold.RBD.main_E_typ
