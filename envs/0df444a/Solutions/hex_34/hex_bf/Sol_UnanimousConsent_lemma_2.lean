-- Prove2me | solution 1 for UnanimousConsent.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:29.554385+00:00
-- url     : https://prove2.me/submissions/784c9bf1-9a86-46e4-bfcd-0b6909d22c08

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening

open MeasureTheory Set Filter Topology

namespace UnanimousConsent
namespace L2

variable {G : Measure ℝ} [IsProbabilityMeasure G]

lemma ae_Θ (hG : G stateSpaceᶜ = 0) : ∀ᵐ x ∂G, x ∈ stateSpace := by
  rw [ae_iff]; exact hG

lemma intg_sub (hG : G stateSpaceᶜ = 0) (c : ℝ) : Integrable (fun θ => θ - c) G := by
  refine Integrable.of_bound (measurable_id.sub measurable_const).aestronglyMeasurable (1 + |c|) ?_
  filter_upwards [ae_Θ hG] with θ hθ
  have h1 : |θ| ≤ 1 := abs_le.mpr hθ
  simp only [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by linarith)

lemma intg_id (hG : G stateSpaceᶜ = 0) : Integrable (fun θ : ℝ => θ) G := by
  simpa using intg_sub hG 0

/-- strict positivity of a set integral of a positive function on a set of positive mass. -/
lemma int_pos {S : Set ℝ} (hS : MeasurableSet S) (hpos : 0 < G S) {h : ℝ → ℝ}
    (hh : IntegrableOn h S G) (hp : ∀ x ∈ S, 0 < h x) : 0 < ∫ x in S, h x ∂G := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hh]
  · refine lt_of_lt_of_le hpos (measure_mono fun x hx => ⟨(hp x hx).ne', hx⟩)
  · filter_upwards [ae_restrict_mem hS] with x hx using (hp x hx).le

lemma int_nonneg {S : Set ℝ} (hS : MeasurableSet S) {h : ℝ → ℝ}
    (hp : ∀ x ∈ S, 0 ≤ h x) : 0 ≤ ∫ x in S, h x ∂G :=
  setIntegral_nonneg hS hp

lemma int_sub_eq (hG : G stateSpaceᶜ = 0) (S : Set ℝ) (c : ℝ) :
    ∫ θ in S, (θ - c) ∂G = ∫ θ in S, θ ∂G - c * G.real S := by
  rw [integral_sub (intg_id hG).integrableOn (integrable_const c), setIntegral_const, smul_eq_mul]
  ring

/-- the exchange identity. -/
lemma exchange (hG : G stateSpaceᶜ = 0) {Θ₁ A : Set ℝ} (h1 : MeasurableSet Θ₁) (hA : MeasurableSet A)
    (c : ℝ) :
    ∫ θ in Θ₁, (θ - c) ∂G = ∫ θ in A, (θ - c) ∂G - ∫ θ in A \ Θ₁, (θ - c) ∂G
      + ∫ θ in Θ₁ \ A, (θ - c) ∂G := by
  have e1 := integral_inter_add_sdiff hA (intg_sub hG c).integrableOn (s := Θ₁) (μ := G)
  have e2 := integral_inter_add_sdiff h1 (intg_sub hG c).integrableOn (s := A) (μ := G)
  rw [inter_comm] at e2
  linarith


lemma int_le_c {S : Set ℝ} (hG : G stateSpaceᶜ = 0) (hS : MeasurableSet S) {c : ℝ}
    (h : ∀ x ∈ S, x ≤ c) : ∫ θ in S, θ ∂G ≤ c * G.real S := by
  have := setIntegral_mono_on (μ := G) (intg_id hG).integrableOn (integrable_const c).integrableOn hS h
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at this

lemma int_ge_c {S : Set ℝ} (hG : G stateSpaceᶜ = 0) (hS : MeasurableSet S) {c : ℝ}
    (h : ∀ x ∈ S, c ≤ x) : c * G.real S ≤ ∫ θ in S, θ ∂G := by
  have := setIntegral_mono_on (μ := G) (integrable_const c).integrableOn (intg_id hG).integrableOn hS h
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at this

lemma ae_inter (hG : G stateSpaceᶜ = 0) (S : Set ℝ) : (S ∩ stateSpace : Set ℝ) =ᵐ[G] S := by
  have h : (stateSpace : Set ℝ) =ᵐ[G] (univ : Set ℝ) := ae_eq_univ.mpr hG
  simpa using (EventuallyEq.rfl (f := S)).inter h

lemma cont_Ici [NullSingletonClass G] {h : ℝ → ℝ} (hh : Integrable h G) :
    Continuous (fun t => ∫ x in Ici t, h x ∂G) := by
  simp_rw [← integral_indicator measurableSet_Ici]
  rw [continuous_iff_continuousAt]
  intro t0
  apply continuousAt_of_dominated (bound := fun x => ‖h x‖)
  · exact Eventually.of_forall fun t => (hh.indicator measurableSet_Ici).aestronglyMeasurable
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Ici t
    · simp [indicator_of_mem hx]
    · simp [indicator_of_notMem hx]
  · exact hh.norm
  · have : ∀ᵐ x ∂G, x ≠ t0 := by rw [ae_iff]; simp
    filter_upwards [this] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hlt
    · have e : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        simp [indicator, not_le.mpr (show x < t from ht)]
      exact continuousAt_const.congr e
    · have e : (fun _ : ℝ => h x) =ᶠ[𝓝 t0] fun t => (Ici t).indicator h x := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        simp [indicator, (show t ≤ x from le_of_lt ht)]
      exact continuousAt_const.congr e

section tails
variable [NullSingletonClass G] (hG : G stateSpaceᶜ = 0) (μ : ℝ)
include hG

lemma T_cont : Continuous (fun t => G.real (Ici t)) := by
  have := cont_Ici (G := G) (integrable_const (1:ℝ))
  simpa [setIntegral_const] using this

omit hG in
lemma T_anti : Antitone (fun t => G.real (Ici t)) :=
  fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)

lemma Φ_cont : Continuous (fun t => ∫ θ in Ici t, (θ - μ) ∂G) := cont_Ici (intg_sub hG μ)

lemma T_one : G.real (Ici (1:ℝ)) = 0 := by
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_singleton (1:ℝ)) hG)
  by_cases h : x = 1
  · exact Or.inl h
  · exact Or.inr fun hx' => h (le_antisymm hx'.2 hx)

lemma Φ_one : ∫ θ in Ici (1:ℝ), (θ - μ) ∂G = 0 := by
  apply setIntegral_measure_zero
  exact (measureReal_eq_zero_iff).mp (T_one hG)

lemma Ico_int {x y : ℝ} (hxy : x ≤ y) :
    ∫ θ in Ico x y, (θ - μ) ∂G = ∫ θ in Ici x, (θ - μ) ∂G - ∫ θ in Ici y, (θ - μ) ∂G := by
  rw [← Ici_sdiff_Ici, setIntegral_sdiff measurableSet_Ici (intg_sub hG μ).integrableOn
    (Ici_subset_Ici.mpr hxy)]

omit hG in
lemma Ico_mass {x y : ℝ} (hxy : x ≤ y) :
    G.real (Ico x y) = G.real (Ici x) - G.real (Ici y) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.mpr hxy) measurableSet_Ici]

lemma lip_gen (hμ : μ ∈ stateSpace) {x y : ℝ} (hxy : x ≤ y) :
    |∫ θ in Ici x, (θ - μ) ∂G - ∫ θ in Ici y, (θ - μ) ∂G| ≤
      2 * (G.real (Ici x) - G.real (Ici y)) := by
  rw [← Ico_int hG μ hxy, ← Ico_mass hxy, ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top _ _)
  filter_upwards [ae_restrict_of_ae (ae_Θ hG)] with θ hθ
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hθ.1, hθ.2, hμ.1, hμ.2]

end tails


section main
variable [NullSingletonClass G] (hG : G stateSpaceᶜ = 0) {μ θμ : ℝ} (hθμ : θμ ∈ stateSpace)
  (hpos : 0 < G (Icc θμ 1)) (htail : ∫ θ in Icc θμ 1, θ ∂G = μ * G.real (Icc θμ 1))
include hG hθμ

lemma Ici_inter : Ici θμ ∩ stateSpace = Icc θμ 1 := by
  ext x; simp only [stateSpace, mem_inter_iff, mem_Ici, mem_Icc]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, by linarith [hθμ.1], h3⟩

lemma T_θ : G.real (Ici θμ) = G.real (Icc θμ 1) := by
  rw [← Ici_inter hG hθμ]; exact measureReal_congr (ae_inter hG _).symm

include htail in
lemma Φ_θ : ∫ θ in Ici θμ, (θ - μ) ∂G = 0 := by
  rw [show (∫ θ in Ici θμ, (θ - μ) ∂G) = ∫ θ in Ici θμ ∩ stateSpace, (θ - μ) ∂G from
    setIntegral_congr_set (ae_inter hG _).symm, Ici_inter hG hθμ, int_sub_eq hG, htail]; ring

omit hθμ in
include hpos htail in
lemma θμ_le_μ : θμ ≤ μ := by
  have h := int_ge_c hG measurableSet_Icc (c := θμ) (S := Icc θμ 1) (fun x hx => hx.1)
  rw [htail] at h
  have hq : 0 < G.real (Icc θμ 1) := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  nlinarith

include hpos htail in
lemma μ_mem : μ ∈ stateSpace :=
  ⟨by linarith [hθμ.1, θμ_le_μ hG hpos htail], by
    have h := int_le_c hG measurableSet_Icc (c := 1) (S := Icc θμ 1) (fun x hx => hx.2)
    rw [htail] at h
    have hq : 0 < G.real (Icc θμ 1) := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
    nlinarith⟩

include htail in
lemma Φ_nonneg {c : ℝ} (hc : θμ ≤ c) : 0 ≤ ∫ θ in Ici c, (θ - μ) ∂G := by
  have h0 := Φ_θ hG hθμ htail
  have hL := Ico_int hG μ hc
  rw [h0, int_sub_eq hG, int_sub_eq hG] at hL
  rw [int_sub_eq hG]
  have h1 := int_le_c hG (measurableSet_Ico (a := θμ) (b := c)) (c := c) (fun x hx => hx.2.le)
  have h2 := int_ge_c hG (measurableSet_Ici (a := c)) (c := c) (fun x hx => hx)
  have m1 : 0 ≤ G.real (Ico θμ c) := measureReal_nonneg
  have m2 : 0 ≤ G.real (Ici c) := measureReal_nonneg
  rcases le_total μ c with h | h
  · nlinarith
  · nlinarith

omit hθμ in
lemma q_eq (hθ' : θμ ∈ stateSpace) : G.real (Icc θμ 1) = 1 - G.real (Iic θμ) := by
  have h := measureReal_add_measureReal_compl (μ := G) (measurableSet_Iic (a := θμ))
  rw [compl_Iic, measureReal_congr (Ioi_ae_eq_Ici (a := θμ)), T_θ hG hθ'] at h
  simp at h; linarith

/-- the selection set. -/
def Sset (G : Measure ℝ) (θμ v : ℝ) : Set ℝ := Icc θμ 1 ∩ {x | G.real (Ici x) = v}

lemma Sset_closed (v : ℝ) : IsClosed (Sset G θμ v) :=
  isClosed_Icc.inter (isClosed_eq (T_cont hG) continuous_const)

lemma Sset_ne {v : ℝ} (hv0 : 0 ≤ v) (hvq : v ≤ G.real (Icc θμ 1)) : (Sset G θμ v).Nonempty := by
  have hle : θμ ≤ 1 := hθμ.2
  obtain ⟨x, hx, hTx⟩ := intermediate_value_Icc' hle (T_cont hG).continuousOn
    (show v ∈ Icc (G.real (Ici (1:ℝ))) (G.real (Ici θμ)) by
      rw [T_one hG, T_θ hG hθμ]; exact ⟨hv0, hvq⟩)
  exact ⟨x, hx, hTx⟩

omit hG hθμ in
lemma Sset_bdd (v : ℝ) : BddBelow (Sset G θμ v) ∧ BddAbove (Sset G θμ v) :=
  ⟨⟨θμ, fun _ hx => hx.1.1⟩, ⟨1, fun _ hx => hx.1.2⟩⟩

lemma sel_mem {v : ℝ} (hv0 : 0 ≤ v) (hvq : v ≤ G.real (Icc θμ 1)) :
    sInf (Sset G θμ v) ∈ Sset G θμ v :=
  (Sset_closed hG hθμ v).csInf_mem (Sset_ne hG hθμ hv0 hvq) (Sset_bdd v).1

lemma selS_mem {v : ℝ} (hv0 : 0 ≤ v) (hvq : v ≤ G.real (Icc θμ 1)) :
    sSup (Sset G θμ v) ∈ Sset G θμ v :=
  (Sset_closed hG hθμ v).csSup_mem (Sset_ne hG hθμ hv0 hvq) (Sset_bdd v).2

lemma sel_anti {v v' : ℝ} (hv' : 0 ≤ v') (hvv : v' ≤ v) (hvq : v ≤ G.real (Icc θμ 1)) :
    sInf (Sset G θμ v) ≤ sInf (Sset G θμ v') := by
  have hm := sel_mem hG hθμ hv' (hvv.trans hvq)
  obtain ⟨x, hx, hTx⟩ := intermediate_value_Icc' hm.1.1 (T_cont hG).continuousOn
    (show v ∈ Icc (G.real (Ici (sInf (Sset G θμ v')))) (G.real (Ici θμ)) by
      rw [hm.2, T_θ hG hθμ]; exact ⟨hvv, hvq⟩)
  exact (csInf_le (Sset_bdd v).1 ⟨⟨hx.1, hx.2.trans hm.1.2⟩, hTx⟩).trans hx.2

lemma selS_anti {v v' : ℝ} (hv' : 0 ≤ v') (hvv : v' ≤ v) (hvq : v ≤ G.real (Icc θμ 1)) :
    sSup (Sset G θμ v) ≤ sSup (Sset G θμ v') := by
  have hm := selS_mem hG hθμ (hv'.trans hvv) hvq
  obtain ⟨y, hy, hTy⟩ := intermediate_value_Icc' hm.1.2 (T_cont hG).continuousOn
    (show v' ∈ Icc (G.real (Ici (1:ℝ))) (G.real (Ici (sSup (Sset G θμ v)))) by
      rw [hm.2, T_one hG]; exact ⟨hv', hvv⟩)
  exact hy.1.trans (le_csSup (Sset_bdd v').2 ⟨⟨hm.1.1.trans hy.1, hy.2⟩, hTy⟩)

lemma sel_q : sInf (Sset G θμ (G.real (Icc θμ 1))) = θμ :=
  le_antisymm (csInf_le (Sset_bdd _).1 ⟨⟨le_rfl, hθμ.2⟩, T_θ hG hθμ⟩)
    (sel_mem hG hθμ measureReal_nonneg le_rfl).1.1

lemma selS_0 : sSup (Sset G θμ 0) = 1 :=
  le_antisymm (selS_mem hG hθμ le_rfl measureReal_nonneg).1.2
    (le_csSup (Sset_bdd _).2 ⟨⟨hθμ.2, le_rfl⟩, T_one hG⟩)

include hpos htail in
lemma lip_sel (sel : ℝ → ℝ) (hT : ∀ v ∈ Icc 0 (G.real (Icc θμ 1)), G.real (Ici (sel v)) = v)
    (hanti : ∀ v ∈ Icc 0 (G.real (Icc θμ 1)), ∀ v' ∈ Icc 0 (G.real (Icc θμ 1)),
      v' ≤ v → sel v ≤ sel v')
    (v : ℝ) (hv : v ∈ Icc 0 (G.real (Icc θμ 1))) (v' : ℝ) (hv' : v' ∈ Icc 0 (G.real (Icc θμ 1))) :
    |∫ θ in Ici (sel v), (θ - μ) ∂G - ∫ θ in Ici (sel v'), (θ - μ) ∂G| ≤ 2 * |v - v'| := by
  have hμ := μ_mem hG hθμ hpos htail
  rcases le_total v' v with h | h
  · have := lip_gen hG μ hμ (hanti v hv v' hv' h)
    rw [hT v hv, hT v' hv'] at this
    rwa [abs_of_nonneg (show (0:ℝ) ≤ v - v' by linarith)]
  · have := lip_gen hG μ hμ (hanti v' hv' v hv h)
    rw [hT v hv, hT v' hv'] at this
    rw [abs_sub_comm v v', abs_of_nonneg (by linarith : (0:ℝ) ≤ v' - v), abs_sub_comm]
    exact this


omit hθμ in
lemma int_lt_c {S : Set ℝ} (hS : MeasurableSet S) (hp : 0 < G S) {c : ℝ}
    (h : ∀ x ∈ S, x < c) : ∫ θ in S, θ ∂G < c * G.real S := by
  have := int_pos hS hp (h := fun θ => c - θ) ((integrable_const c).sub (intg_id hG)).integrableOn
    (fun x hx => sub_pos.mpr (h x hx))
  rw [integral_sub (integrable_const c).integrableOn (intg_id hG).integrableOn, setIntegral_const,
    smul_eq_mul] at this
  linarith

include hpos htail in
lemma interval_exists {p : ℝ} (hp : 0 < p) (hpq : p < G.real (Icc θμ 1)) :
    ∃ a b : ℝ, a < b ∧ InducesPair G (intervalSet a b) p μ := by
  set q := G.real (Icc θμ 1) with hq
  have hμ := μ_mem hG hθμ hpos htail
  let Φ : ℝ → ℝ := fun x => ∫ θ in Ici x, (θ - μ) ∂G
  let sel : ℝ → ℝ := fun v => sInf (Sset G θμ v)
  let selS : ℝ → ℝ := fun v => sSup (Sset G θμ v)
  have lip1 := lip_sel hG hθμ hpos htail sel (fun v hv => (sel_mem hG hθμ hv.1 hv.2).2)
    (fun v hv v' hv' h => sel_anti hG hθμ hv'.1 h hv.2)
  have lip2 := lip_sel hG hθμ hpos htail selS (fun v hv => (selS_mem hG hθμ hv.1 hv.2).2)
    (fun v hv v' hv' h => selS_anti hG hθμ hv'.1 h hv.2)
  let ψ : ℝ → ℝ := fun r => Φ (sel (q - r)) - Φ (selS (q - p - r))
  have hc1 : ContinuousOn (fun r => Φ (sel (q - r))) (Icc 0 (q - p)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun r hr r' hr' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    have := lip1 (q - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      (q - r') ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    rw [show q - r - (q - r') = -(r - r') by ring, abs_neg] at this
    simpa using this
  have hc2 : ContinuousOn (fun r => Φ (selS (q - p - r))) (Icc 0 (q - p)) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun r hr r' hr' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq]
    have := lip2 (q - p - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      (q - p - r') ⟨by linarith [hr'.2], by linarith [hr'.1]⟩
    rw [show q - p - r - (q - p - r') = -(r - r') by ring, abs_neg] at this
    simpa using this
  have hψ0 : ψ 0 ≤ 0 := by
    simp only [ψ, sub_zero]
    have e : sel q = θμ := sel_q hG hθμ
    rw [e]
    have h1 : Φ θμ = 0 := Φ_θ hG hθμ htail
    have h2 : 0 ≤ Φ (selS (q - p)) :=
      Φ_nonneg hG hθμ htail (selS_mem hG hθμ (by linarith) (by linarith)).1.1
    linarith
  have hψ1 : 0 ≤ ψ (q - p) := by
    simp only [ψ, sub_sub_cancel, sub_self]
    have e : selS 0 = 1 := selS_0 hG hθμ
    rw [e]
    have h1 : Φ 1 = 0 := Φ_one hG μ
    have h2 : 0 ≤ Φ (sel p) := Φ_nonneg hG hθμ htail (sel_mem hG hθμ hp.le hpq.le).1.1
    linarith
  obtain ⟨r, hr, hψr⟩ := intermediate_value_Icc (by linarith : (0:ℝ) ≤ q - p) (hc1.sub hc2)
    ⟨hψ0, hψ1⟩
  have ma := sel_mem hG hθμ (v := q - r) (by linarith [hr.2]) (by linarith [hr.1])
  have mb := selS_mem hG hθμ (v := q - p - r) (by linarith [hr.2]) (by linarith [hr.1])
  set a := sel (q - r) with ha
  set b := selS (q - p - r) with hb
  have hab : a < b := by
    by_contra hc; push Not at hc
    have := T_anti (G := G) hc
    simp only at this
    rw [ma.2, mb.2] at this; linarith
  have hI : intervalSet a b = Icc a b := by
    ext x; simp only [intervalSet, stateSpace, mem_inter_iff, mem_Icc]
    constructor
    · rintro ⟨-, h⟩; exact h
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith [hθμ.1, ma.1.1], by linarith [mb.1.2]⟩, h1, h2⟩
  have hmass : G.real (Icc a b) = p := by
    rw [← measureReal_congr (Ico_ae_eq_Icc (a := a) (b := b)), Ico_mass hab.le, ma.2, mb.2]; ring
  have hint : ∫ θ in Icc a b, (θ - μ) ∂G = 0 := by
    rw [← setIntegral_congr_set (Ico_ae_eq_Icc (a := a) (b := b)), Ico_int hG μ hab.le]
    exact hψr
  refine ⟨a, b, hab, ?_⟩
  rw [hI]
  refine ⟨measurableSet_Icc, ?_, hmass, ?_⟩
  · intro x hx; exact ⟨by linarith [hθμ.1, ma.1.1, hx.1], by linarith [mb.1.2, hx.2]⟩
  · rw [int_sub_eq hG, hmass] at hint; linarith


/-- the exchange decomposition. -/
lemma decomp {Θ₁ : Set ℝ} (h1 : MeasurableSet Θ₁) :
    ∫ θ in Θ₁, θ ∂G = ∫ θ in Θ₁ ∩ Icc θμ 1, θ ∂G + ∫ θ in Θ₁ \ Icc θμ 1, θ ∂G ∧
    ∫ θ in Icc θμ 1, θ ∂G = ∫ θ in Θ₁ ∩ Icc θμ 1, θ ∂G + ∫ θ in Icc θμ 1 \ Θ₁, θ ∂G ∧
    G.real Θ₁ = G.real (Θ₁ ∩ Icc θμ 1) + G.real (Θ₁ \ Icc θμ 1) ∧
    G.real (Icc θμ 1) = G.real (Θ₁ ∩ Icc θμ 1) + G.real (Icc θμ 1 \ Θ₁) := by
  refine ⟨(integral_inter_add_sdiff measurableSet_Icc (intg_id hG).integrableOn).symm, ?_,
    (measureReal_inter_add_sdiff measurableSet_Icc).symm, ?_⟩
  · rw [inter_comm]; exact (integral_inter_add_sdiff h1 (intg_id hG).integrableOn).symm
  · rw [inter_comm]; exact (measureReal_inter_add_sdiff h1).symm

lemma out_lt {Θ₁ : Set ℝ} (hsub : Θ₁ ⊆ stateSpace) : ∀ x ∈ Θ₁ \ Icc θμ 1, x < θμ := by
  intro x hx
  by_contra h; push Not at h
  exact hx.2 ⟨h, (hsub hx.1).2⟩

omit hG hθμ in
lemma in_ge {Θ₁ : Set ℝ} : ∀ x ∈ Icc θμ 1 \ Θ₁, θμ ≤ x := fun x hx => hx.1.1

include hpos htail in
lemma part_a {Θ₁ : Set ℝ} {p : ℝ} (h : InducesPair G Θ₁ p μ) : p ≤ G.real (Icc θμ 1) := by
  obtain ⟨hm, hsub, hp, hint⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := decomp hG hθμ (θμ := θμ) hm
  by_contra hc; push Not at hc
  have hle : G.real (Θ₁ ∩ Icc θμ 1) ≤ G.real (Icc θμ 1) := measureReal_mono inter_subset_right
  have hm1 : 0 < G.real (Θ₁ \ Icc θμ 1) := by linarith
  have hm1' : 0 < G (Θ₁ \ Icc θμ 1) := by
    rw [measureReal_def] at hm1; exact ENNReal.toReal_pos_iff.mp hm1 |>.1
  have hY := int_lt_c hG (hm.diff measurableSet_Icc) hm1' (out_lt hG hθμ hsub)
  have hZ := int_ge_c hG (measurableSet_Icc.diff hm) (c := θμ) (in_ge (Θ₁ := Θ₁))
  have hμθ := θμ_le_μ hG hpos htail
  rw [hint] at e1; rw [htail] at e2
  rw [hp] at e3
  have k1 : θμ * G.real (Θ₁ \ Icc θμ 1) - θμ * G.real (Icc θμ 1 \ Θ₁) =
      θμ * p - θμ * G.real (Icc θμ 1) := by rw [e3, e4]; ring
  have k2 := mul_nonneg (sub_nonneg.mpr hμθ) (sub_nonneg.mpr hc.le)
  have k3 : p * μ - μ * G.real (Icc θμ 1) = (μ - θμ) * (p - G.real (Icc θμ 1)) +
      (θμ * p - θμ * G.real (Icc θμ 1)) := by ring
  linarith

include hpos htail in
lemma part_b {Θ₁ : Set ℝ} {p : ℝ} (h : InducesPair G Θ₁ p μ) (hpq : p = G.real (Icc θμ 1)) :
    G (symmDiff Θ₁ (Icc θμ 1)) = 0 := by
  obtain ⟨hm, hsub, hp, hint⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := decomp hG hθμ (θμ := θμ) hm
  have h1 : G (Θ₁ \ Icc θμ 1) = 0 := by
    by_contra hc
    have hm1' : 0 < G (Θ₁ \ Icc θμ 1) := pos_iff_ne_zero.mpr hc
    have hY := int_lt_c hG (hm.diff measurableSet_Icc) hm1' (out_lt hG hθμ hsub)
    have hZ := int_ge_c hG (measurableSet_Icc.diff hm) (c := θμ) (in_ge (Θ₁ := Θ₁))
    rw [hint] at e1; rw [htail] at e2
    rw [hp] at e3
    rw [← hpq] at e2 e4
    have k1 : θμ * G.real (Θ₁ \ Icc θμ 1) = θμ * G.real (Icc θμ 1 \ Θ₁) := by
      have : G.real (Θ₁ \ Icc θμ 1) = G.real (Icc θμ 1 \ Θ₁) := by linarith
      rw [this]
    have k2 : p * μ = μ * p := by ring
    linarith
  have h1r : G.real (Θ₁ \ Icc θμ 1) = 0 := by rw [measureReal_def, h1]; rfl
  have h2r : G.real (Icc θμ 1 \ Θ₁) = 0 := by linarith
  have h2 : G (Icc θμ 1 \ Θ₁) = 0 := (measureReal_eq_zero_iff).mp h2r
  rw [Set.symmDiff_def]
  exact measure_union_null h1 h2

include hpos htail in
lemma part_c {p : ℝ} (hp : 0 < p) (hpq : p < G.real (Icc θμ 1)) (t : ℝ) :
    ¬ InducesPair G (thresholdSet t) p μ := by
  rintro ⟨hm, -, hpm, hint⟩
  rcases le_or_gt t θμ with ht | ht
  · have hsub : Icc θμ 1 ⊆ thresholdSet t := fun x hx =>
      ⟨⟨by linarith [hθμ.1, hx.1], hx.2⟩, show t ≤ x by linarith [hx.1]⟩
    have := measureReal_mono (μ := G) hsub
    linarith
  · have hsub : thresholdSet t ⊆ Icc θμ 1 := fun x hx =>
      ⟨by linarith [show t ≤ x from hx.2], hx.1.2⟩
    have hmass := measureReal_sdiff (μ := G) hsub hm
    rw [hpm] at hmass
    have hm2 : 0 < G (Icc θμ 1 \ thresholdSet t) := by
      have : 0 < G.real (Icc θμ 1 \ thresholdSet t) := by linarith
      rw [measureReal_def] at this; exact ENNReal.toReal_pos_iff.mp this |>.1
    have hlt : ∀ x ∈ Icc θμ 1 \ thresholdSet t, x < t := by
      intro x hx; by_contra h; push Not at h
      exact hx.2 ⟨⟨by linarith [hθμ.1, hx.1.1], hx.1.2⟩, h⟩
    have hZ := int_lt_c hG (measurableSet_Icc.diff hm) hm2 hlt
    have hX := int_ge_c hG hm (c := t) (fun x hx => show t ≤ x from hx.2)
    have hsplit := integral_inter_add_sdiff hm (intg_id hG).integrableOn (s := Icc θμ 1) (μ := G)
    rw [inter_eq_right.mpr hsub] at hsplit
    rw [htail] at hsplit
    rw [hint, hpm] at hX
    rw [hint] at hsplit
    rw [hmass] at hZ
    have h1 : t ≤ μ := by
      by_contra h; push Not at h
      have := mul_lt_mul_of_pos_left h hp
      linarith [mul_comm p μ, mul_comm p t]
    have k := mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hpq).le
    have k2 : (μ - t) * (G.real (Icc θμ 1) - p) = μ * G.real (Icc θμ 1) - p * μ
      - (t * (G.real (Icc θμ 1) - p)) := by ring
    linarith

end main

end L2

open L2 in
theorem lemma_2_proof (G : Measure ℝ) [IsProbabilityMeasure G] (hG : G stateSpaceᶜ = 0)
    (hGd : G ≪ volume) (μ θμ : ℝ) (hμ : priorMean G ≤ μ) (hμ1 : μ ≤ 1)
    (hθμ : θμ ∈ stateSpace) (hpos : 0 < G (Icc θμ 1))
    (htail : ∫ θ in Icc θμ 1, θ ∂G = μ * G.real (Icc θμ 1)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((∃ Θ₁, InducesPair G Θ₁ p μ) ↔ p ≤ 1 - G.real (Iic θμ)) ∧
    (p = 1 - G.real (Iic θμ) →
      ∀ Θ₁, InducesPair G Θ₁ p μ → G (symmDiff Θ₁ (Icc θμ 1)) = 0) ∧
    (p < 1 - G.real (Iic θμ) →
      (0 < p → ∀ t : ℝ, ¬ InducesPair G (thresholdSet t) p μ) ∧
        ∃ a b : ℝ, a < b ∧ InducesPair G (intervalSet a b) p μ) := by
  have : NullSingletonClass G := ⟨fun x => hGd (measure_singleton x)⟩
  rw [← q_eq hG hθμ]
  have hint_ex : p < G.real (Icc θμ 1) → ∃ a b : ℝ, a < b ∧ InducesPair G (intervalSet a b) p μ := by
    intro hpq
    rcases hp0.lt_or_eq with hp | hp
    · exact interval_exists hG hθμ hpos htail hp hpq
    · subst hp
      refine ⟨2, 3, by norm_num, ?_⟩
      have he : intervalSet 2 3 = ∅ := by
        ext x; simp only [intervalSet, stateSpace, mem_inter_iff, mem_Icc, mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨-, h1⟩, h2, -⟩; linarith
      rw [he]
      exact ⟨MeasurableSet.empty, empty_subset _, by simp, by simp⟩
  refine ⟨⟨fun ⟨Θ₁, h⟩ => part_a hG hθμ hpos htail h, fun hpq => ?_⟩,
    fun hpq Θ₁ h => part_b hG hθμ hpos htail h hpq,
    fun hpq => ⟨fun hp t => part_c hG hθμ hpos htail hp hpq t, hint_ex hpq⟩⟩
  rcases hpq.lt_or_eq with hpq | hpq
  · obtain ⟨a, b, -, h⟩ := hint_ex hpq
    exact ⟨_, h⟩
  · refine ⟨Icc θμ 1, measurableSet_Icc, fun x hx => ⟨by linarith [hθμ.1, hx.1], hx.2⟩,
      hpq.symm, ?_⟩
    rw [htail, hpq]; ring

end UnanimousConsent

open UnanimousConsent

theorem solution (G : Measure ℝ) [IsProbabilityMeasure G] (hG : G stateSpaceᶜ = 0)
    (hGd : G ≪ volume) (μ θμ : ℝ) (hμ : priorMean G ≤ μ) (hμ1 : μ ≤ 1)
    (hθμ : θμ ∈ stateSpace) (hpos : 0 < G (Icc θμ 1))
    (htail : ∫ θ in Icc θμ 1, θ ∂G = μ * G.real (Icc θμ 1)) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((∃ Θ₁, InducesPair G Θ₁ p μ) ↔ p ≤ 1 - G.real (Iic θμ)) ∧
    (p = 1 - G.real (Iic θμ) →
      ∀ Θ₁, InducesPair G Θ₁ p μ → G (symmDiff Θ₁ (Icc θμ 1)) = 0) ∧
    (p < 1 - G.real (Iic θμ) →
      (0 < p → ∀ t : ℝ, ¬ InducesPair G (thresholdSet t) p μ) ∧
        ∃ a b : ℝ, a < b ∧ InducesPair G (intervalSet a b) p μ) :=
  lemma_2_proof G hG hGd μ θμ hμ hμ1 hθμ hpos htail p hp0 hp1
