-- Prove2me | solution 1 for DynPrincipalAgent.HJB.proposition_4_1_shift_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:31:34.800122+00:00
-- url     : https://prove2.me/submissions/e62b88da-575b-4afa-8c03-07a7bef97d60

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

namespace DynPrincipalAgent.HJB
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ)

lemma Λ₀_pos (hM : M.A22) : 0 < M.Λ₀ := lt_of_lt_of_le one_pos hM.Λ₀_ge_one

lemma dh_strictMono (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMono (deriv (M.h θ s)) := by
  have hΛ := Λ₀_pos M hM
  apply strictMono_of_deriv_pos
  intro α
  exact lt_of_lt_of_le (by positivity) (hM.h_deriv2 θ s hs α).1

lemma dh_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    deriv (M.h θ s) 0 = 0 := by
  have hmin : IsLocalMin (M.h θ s) 0 := Filter.Eventually.of_forall (fun α => by
    rw [hM.h_zero θ s hs]; exact hM.h_nonneg θ s hs α)
  exact hmin.deriv_eq_zero

lemma Ih_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.Ih θ s 0 = 0 := by
  have hinj := (dh_strictMono M hM θ hs).injective
  unfold Model.Ih
  conv_lhs => rw [← dh_zero M hM θ hs]
  exact Function.leftInverse_invFun hinj 0

lemma H_zero (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) : M.H θ s 0 = 0 := by
  unfold Model.H
  rw [Ih_zero M hM θ hs, hM.h_zero θ s hs]; ring

lemma f_strictMonoOn (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    StrictMonoOn (M.f θ s) (Iic M.C₀) := by
  have hΛ := Λ₀_pos M hM
  apply strictMonoOn_of_deriv_pos (convex_Iic _)
  · exact (hM.f_diff θ s hs).1.continuous.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    exact lt_of_lt_of_le (by positivity) (hM.f_deriv_ge θ s hs x (le_of_lt hx))

/-- `f'(η) ≥ f'(C₀) + (C₀ - η)/Λ₀` for `η ≤ C₀`. -/
lemma df_lower (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    deriv (M.f θ s) M.C₀ + (M.C₀ - η) / M.Λ₀ ≤ deriv (M.f θ s) η := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set g : ℝ → ℝ := fun y => deriv (M.f θ s) y + y / M.Λ₀ with hg
  have hgd : ∀ y, HasDerivAt g (deriv (deriv (M.f θ s)) y + 1 / M.Λ₀) y := by
    intro y
    have h1 := (hd2 y).hasDerivAt
    have h2 := (hasDerivAt_id y).div_const M.Λ₀
    have := h1.add h2
    simp only [id] at this
    exact this
  have hanti : AntitoneOn g (Iic M.C₀) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hgd y).continuousAt).continuousOn
    · exact fun y _ => (hgd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hgd y).deriv]
      have := hM.f_deriv2_le θ s hs y (le_of_lt hy)
      have : -1 / M.Λ₀ + 1 / M.Λ₀ = 0 := by ring
      linarith
  have := hanti hη (le_refl M.C₀) hη
  simp only [g] at this
  have e : (M.C₀ - η) / M.Λ₀ = M.C₀ / M.Λ₀ - η / M.Λ₀ := by ring
  linarith

/-- Quadratic bound: `f(η) ≤ f(C₀) - (C₀ - η)^2 / (2 Λ₀)` for `η ≤ C₀`. -/
lemma f_quad (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.f θ s η ≤ M.f θ s M.C₀ - (M.C₀ - η) ^ 2 / (2 * M.Λ₀) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.f_diff θ s hs
  set ψ : ℝ → ℝ := fun y => M.f θ s y + (M.C₀ - y) ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.f θ s) y - (M.C₀ - y) / M.Λ₀) y := by
    intro y
    have h1 := (hd1 y).hasDerivAt
    have h2 : HasDerivAt (fun y => (M.C₀ - y) ^ 2 / (2 * M.Λ₀))
        (2 * (M.C₀ - y) ^ 1 * (-1) / (2 * M.Λ₀)) y := by
      have := ((hasDerivAt_id y).const_sub M.C₀).pow 2
      simpa using this.div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact (h1.add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn ψ (Iic M.C₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
    · exact (continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt).continuousOn
    · exact fun y _ => (hψd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Iic] at hy
      rw [(hψd y).deriv]
      have h1 := df_lower M hM θ hs (le_of_lt hy)
      have h2 := hM.f_deriv_ge θ s hs M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      linarith
  have := hmono hη (le_refl M.C₀) hη
  simp only [ψ, sub_self] at this
  have h0 : (0:ℝ) ^ 2 / (2 * M.Λ₀) = 0 := by simp
  linarith

lemma f_continuous (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) :
    Continuous (M.f θ s) := (hM.f_diff θ s hs).1.continuous

/-- Existence of a preimage `η ≤ C₀` of any `y ≤ f(C₀)`. -/
lemma f_surj (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : ∃ η, η ≤ M.C₀ ∧ M.f θ s η = y := by
  have hΛ := Λ₀_pos M hM
  set η₀ := M.C₀ - Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) with hη₀
  have hsq : 0 ≤ Real.sqrt (2 * M.Λ₀ * (M.f θ s M.C₀ - y)) := Real.sqrt_nonneg _
  have hle : η₀ ≤ M.C₀ := by linarith
  have hfη₀ : M.f θ s η₀ ≤ y := by
    have := f_quad M hM θ hs hle
    have e : (M.C₀ - η₀) ^ 2 = 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
      rw [hη₀, sub_sub_cancel, Real.sq_sqrt (by nlinarith)]
    rw [e] at this
    have : 2 * M.Λ₀ * (M.f θ s M.C₀ - y) / (2 * M.Λ₀) = M.f θ s M.C₀ - y := by
      field_simp
    linarith
  obtain ⟨η, hη, hfη⟩ := intermediate_value_Icc hle (f_continuous M hM θ hs).continuousOn
    ⟨hfη₀, hy⟩
  exact ⟨η, hη.2, hfη⟩

lemma If_spec (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) : M.If θ s y ≤ M.C₀ ∧ M.f θ s (M.If θ s y) = y := by
  obtain ⟨η, hη, hfη⟩ := f_surj M hM θ hs hy
  refine ⟨(Function.invFun (fun η : Set.Iic M.C₀ => M.f θ s η) y).2, ?_⟩
  have := @Function.invFun_eq (Set.Iic M.C₀) ℝ ⟨⟨M.C₀, Set.mem_Iic.mpr le_rfl⟩⟩
    (fun η : Set.Iic M.C₀ => M.f θ s η) y ⟨⟨η, hη⟩, hfη⟩
  exact this

lemma If_sq (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y : ℝ}
    (hy : y ≤ M.f θ s M.C₀) :
    (M.C₀ - M.If θ s y) ^ 2 ≤ 2 * M.Λ₀ * (M.f θ s M.C₀ - y) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  have := f_quad M hM θ hs h1
  rw [h2] at this
  have h3 : (M.C₀ - M.If θ s y) ^ 2 / (2 * M.Λ₀) ≤ M.f θ s M.C₀ - y := by linarith
  rwa [div_le_iff₀ (by positivity), mul_comm] at h3

lemma If_le_iff (hM : M.A22) (θ : Θ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {y a : ℝ}
    (hy : y ≤ M.f θ s M.C₀) (ha : a ≤ M.C₀) :
    M.If θ s y ≤ a ↔ y ≤ M.f θ s a := by
  obtain ⟨h1, h2⟩ := If_spec M hM θ hs hy
  conv_rhs => rw [← h2]
  exact ((f_strictMonoOn M hM θ hs).le_iff_le h1 ha).symm


/-! ### The deterministic contract (3.6) -/

section Eta
variable (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

/-- `ε_n = (L̄ - x)/n`. -/
noncomputable def eps : ℝ := (M.Lbar θ t - x) / n

lemma eps_nonneg (hx : x ≤ M.Lbar θ t) : 0 ≤ eps M θ t x n := by
  unfold eps; apply div_nonneg <;> [linarith; positivity]

lemma eta_b1 {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s < t + eps M θ t x n) :
    M.eta36 θ t x n s = M.If θ s (M.f θ s M.C₀ - n) := by
  unfold Model.eta36; rw [if_pos ⟨h1, h2⟩]

lemma eta_b2 {s : ℝ} (h1 : (t:ℝ) + eps M θ t x n ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s = M.C₀ := by
  unfold Model.eta36
  rw [if_neg (fun h => by unfold eps at h1; linarith [h.2]), if_pos ⟨h1, h2⟩]

lemma s_mem_of (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) : s ∈ Icc (0:ℝ) M.T :=
  ⟨le_trans (NNReal.coe_nonneg t) h1, by linarith⟩

lemma f_eta_b1 (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s)
    (h2 : s < t + eps M θ t x n) :
    M.f θ s (M.eta36 θ t x n s) = M.f θ s M.C₀ - n := by
  rw [eta_b1 M θ t x n h1 h2]
  exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h2) (by linarith [Nat.cast_nonneg (α := ℝ) n])).2

lemma eta_le (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.eta36 θ t x n s ≤ M.C₀ := by
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    exact (If_spec M hM θ (s_mem_of M θ t x n hε h1 h) (by linarith [Nat.cast_nonneg (α := ℝ) n])).1
  · rw [eta_b2 M θ t x n h h2]

lemma eta_ge (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ} (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    M.C₀ - Real.sqrt (2 * M.Λ₀ * n) ≤ M.eta36 θ t x n s := by
  have hΛ := Λ₀_pos M hM
  rcases lt_or_ge s (t + eps M θ t x n) with h | h
  · rw [eta_b1 M θ t x n h1 h]
    have hs := s_mem_of M θ t x n hε h1 h
    have hy : M.f θ s M.C₀ - n ≤ M.f θ s M.C₀ := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsq := If_sq M hM θ hs hy
    have h3 : M.C₀ - M.If θ s (M.f θ s M.C₀ - n) ≤ Real.sqrt (2 * M.Λ₀ * n) := by
      rw [show M.f θ s M.C₀ - (M.f θ s M.C₀ - n) = (n:ℝ) by ring] at hsq
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · rw [eta_b2 M θ t x n h h2]
    linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma If_measSet (hM : M.A22) (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (0:ℝ) M.T) (g : ℝ → ℝ)
    (hg : Measurable g) (hgle : ∀ s ∈ A, g s ≤ M.f θ s M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {s | M.If θ s (g s) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hs; exact le_trans (If_spec M hM θ (hAT hs) (hgle s hs)).1 ha
    rw [this]; exact hA
  · have : A ∩ {s | M.If θ s (g s) ≤ a} = A ∩ {s | g s ≤ M.f θ s a} := by
      ext s; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hs; exact If_le_iff M hM θ (hAT hs) (hgle s hs) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma f_meas_s (hM : M.A22) {a : ℝ} : Measurable (fun s => M.f θ s a) :=
  hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))

lemma eta_measurable (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    Measurable (fun s : ℝ => M.eta36 θ t x n s) := by
  apply measurable_of_Iic
  intro a
  set e := eps M θ t x n with he
  have key : (fun s : ℝ => M.eta36 θ t x n s) ⁻¹' Iic a =
      (Ico (t:ℝ) (t + e) ∩ {s | M.If θ s (M.f θ s M.C₀ - n) ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ Icc ((t:ℝ) + e) M.T) ∩ {_s | M.C₀ ≤ a}) ∪
      (((Ico (t:ℝ) (t + e))ᶜ ∩ (Icc ((t:ℝ) + e) M.T)ᶜ) ∩ {_s | (0:ℝ) ≤ a}) := by
    ext s
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_Ico, mem_Icc, mem_compl_iff,
      mem_setOf_eq, Model.eta36, he, eps]
    split_ifs <;> tauto
  rw [key]
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) ?_
  · refine If_measSet M θ hM _ measurableSet_Ico ?_ _ ?_ ?_ a
    · intro s hs; exact s_mem_of M θ t x n hε hs.1 hs.2
    · exact (f_meas_s M θ hM).sub measurable_const
    · intro s _; linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc).inter
      (by by_cases h : M.C₀ ≤ a <;> simp [h])
  · exact (measurableSet_Ico.compl.inter measurableSet_Icc.compl).inter
      (by by_cases h : (0:ℝ) ≤ a <;> simp [h])


lemma f_eta_eq (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {r : ℝ} (h1 : (t:ℝ) ≤ r)
    (h2 : r ≤ M.T) :
    M.f θ r (M.eta36 θ t x n r) =
      M.f θ r M.C₀ - (if r < t + eps M θ t x n then (n:ℝ) else 0) := by
  split_ifs with h
  · exact f_eta_b1 M θ t x n hM hε h1 h
  · rw [eta_b2 M θ t x n (not_lt.1 h) h2]; ring

lemma f_C₀_bound (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : |M.f θ r M.C₀| ≤ M.Λ₀ := by
  have hΛ := Λ₀_pos M hM
  have h1 := hM.f_le θ r hr M.C₀ le_rfl
  have h2 := hM.f_C₀_ge θ r hr
  have : 0 < 1 / M.Λ₀ := by positivity
  have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  rw [abs_le]; constructor <;> linarith

lemma intOn_fC₀ (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r M.C₀) (Icc a b) := by
  refine Measure.integrableOn_of_bounded (M := M.Λ₀) (by simp)
    (f_meas_s M θ hM).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr =>
    by rw [Real.norm_eq_abs]; exact f_C₀_bound M θ hM ⟨le_trans ha hr.1, le_trans hr.2 hb⟩

lemma intOn_feta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {a b : ℝ} (ha : (t:ℝ) ≤ a)
    (hb : b ≤ M.T) :
    IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc a b) := by
  have hmeas : Measurable (fun r => M.f θ r (M.eta36 θ t x n r)) :=
    hM.f_meas.comp (measurable_const.prodMk (measurable_id.prodMk (eta_measurable M θ t x n hM hε)))
  refine Measure.integrableOn_of_bounded (M := M.Λ₀ + n) (by simp) hmeas.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have hr1 : (t:ℝ) ≤ r := le_trans ha hr.1
  have hr2 : r ≤ M.T := le_trans hr.2 hb
  rw [Real.norm_eq_abs, f_eta_eq M θ t x n hM hε hr1 hr2]
  have hb' := f_C₀_bound M θ hM ⟨le_trans (NNReal.coe_nonneg t) hr1, hr2⟩
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  split_ifs <;> rw [abs_le] at hb' ⊢ <;> constructor <;> linarith [hb'.1, hb'.2]

lemma int_f_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) {s : ℝ}
    (h1 : (t:ℝ) ≤ s) (h2 : s ≤ M.T) :
    ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
      (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) - n * (min s (t + eps M θ t x n) - t) := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  rcases lt_or_ge s (t + e) with hs | hs
  · rw [min_eq_left hs.le]
    have : ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t:ℝ) s, (M.f θ r M.C₀ - n) := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      exact f_eta_b1 M θ t x n hM hε hr.1 (lt_of_le_of_lt hr.2 hs)
    have h3 := integral_sub (μ := volume.restrict (Icc (t:ℝ) s)) (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2)
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [this, h3, setIntegral_const, Real.volume_real_Icc_of_le h1, smul_eq_mul]
    ring
  · rw [min_eq_right hs]
    have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) s = Icc (t:ℝ) s :=
      Set.Ico_union_Icc_eq_Icc (by linarith) hs
    have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) s) :=
      Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
    have hI1 : IntegrableOn (fun r => M.f θ r M.C₀) (Ico (t:ℝ) (t + e)) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hI2 : IntegrableOn (fun r => M.f θ r M.C₀) (Icc (t + e) s) :=
      (intOn_fC₀ M θ hM (NNReal.coe_nonneg t) h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    have hJ1 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Ico (t:ℝ) (t + e)) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
    have hJ2 : IntegrableOn (fun r => M.f θ r (M.eta36 θ t x n r)) (Icc (t + e) s) :=
      (intOn_feta M θ t x n hM hε le_rfl h2).mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, hr.2⟩)
    rw [← hU, setIntegral_union hD measurableSet_Icc hJ1 hJ2, setIntegral_union hD measurableSet_Icc hI1 hI2]
    have e1 : ∫ r in Ico (t:ℝ) (t + e), M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Ico (t:ℝ) (t + e), (M.f θ r M.C₀ - n) :=
      setIntegral_congr_fun measurableSet_Ico fun r hr => f_eta_b1 M θ t x n hM hε hr.1 hr.2
    have e2 : ∫ r in Icc (t + e) s, M.f θ r (M.eta36 θ t x n r) =
        ∫ r in Icc (t + e) s, M.f θ r M.C₀ :=
      setIntegral_congr_fun measurableSet_Icc fun r hr => by
        rw [eta_b2 M θ t x n hr.1 (le_trans hr.2 h2)]
    have h3 := integral_sub (μ := volume.restrict (Ico (t:ℝ) (t + e))) hI1
      (integrableOn_const (C := (n:ℝ)) (by simp))
    rw [e1, e2, h3, setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul]
    ring

end Eta

end L34
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace Q71e

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

/-- The modified payment of (4.11): on `[t, t + δ/n)` the payment is lowered so that the drift
`f(θ; s, η_s)` drops by `n`; afterwards it is unchanged. -/
noncomputable def shiftEta {Ω : Type} (t : ℝ≥0) (δ n : ℝ) (η : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun r ω => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω

/-- Measurability of `p ↦ I_f(θ; s(p), g(p))` on a measurable set where it is well defined. -/
lemma If_measSet' (hM : M.A22) {α : Type} [MeasurableSpace α] (A : Set α) (hA : MeasurableSet A)
    (s g : α → ℝ) (hs : Measurable s) (hg : Measurable g)
    (hAT : ∀ p ∈ A, s p ∈ Icc (0:ℝ) M.T) (hgle : ∀ p ∈ A, g p ≤ M.f θ (s p) M.C₀) (a : ℝ) :
    MeasurableSet (A ∩ {p | M.If θ (s p) (g p) ≤ a}) := by
  by_cases ha : M.C₀ ≤ a
  · have : A ∩ {p | M.If θ (s p) (g p) ≤ a} = A := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, and_iff_left_iff_imp]
      intro hp; exact le_trans (L34.If_spec M hM θ (hAT p hp) (hgle p hp)).1 ha
    rw [this]; exact hA
  · have : A ∩ {p | M.If θ (s p) (g p) ≤ a} = A ∩ {p | g p ≤ M.f θ (s p) a} := by
      ext p; simp only [mem_inter_iff, mem_setOf_eq, and_congr_right_iff]
      intro hp
      exact L34.If_le_iff M hM θ (hAT p hp) (hgle p hp) (le_of_lt (not_le.1 ha))
    rw [this]
    refine hA.inter (measurableSet_le hg ?_)
    exact hM.f_meas.comp (measurable_const.prodMk (hs.prodMk measurable_const))

/-- Proof of Proposition 4.1 / Theorem 7.1 (i): the contract (4.11) is admissible. If
`(η, Z) ∈ 𝒜^θ_{t,x+δ}` (with continuous Itô integral `J`), `δ > 0`, `n > 0` and `t + δ/n ≤ T`, then
`(ηⁿ, Z) ∈ 𝒜^θ_{t,x}` with the same `J`, and `ηⁿ ≤ η` on `[t, T]`. -/
theorem shift_admissible (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (x δ n : ℝ) (hδ : 0 < δ) (hn : 0 < n) (hδn : (t : ℝ) + δ / n ≤ M.T)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t (x + δ) η Z J) :
    M.InAWith S θ t x (shiftEta M θ t δ n η) Z J ∧
      ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, shiftEta M θ t δ n η r ω ≤ η r ω := by
  obtain ⟨⟨hηp, K, hηb⟩, hZ, hJ, hae⟩ := hA
  have hΛ := L34.Λ₀_pos M hM
  have hC0 := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  set ηn := shiftEta M θ t δ n η with hηn
  set K1 : ℝ := max K 0 with hK1
  -- the region where the payment is modified lies in `[t, T]`
  have hreg : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n →
      (r : ℝ) ∈ Icc (0:ℝ) M.T ∧ r ≤ M.T := by
    intro r h1 h2
    have : (r : ℝ) ≤ M.T := by linarith
    exact ⟨⟨r.2, this⟩, by exact_mod_cast this⟩
  have hy : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n → ∀ ω,
      M.f θ r (η r ω) - n ≤ M.f θ r M.C₀ := by
    intro r h1 h2 ω
    obtain ⟨hr, hrT⟩ := hreg r h1 h2
    have h3 := (hηb r h1 hrT ω).2
    have h4 : M.f θ r (η r ω) ≤ M.f θ r M.C₀ :=
      (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 h3) (mem_Iic.2 le_rfl) h3
    linarith
  -- uniform lower bound on the modified part
  set B : ℝ := 2 * M.Λ₀ * (-M.f θ 0 (-K1) + M.ρ M.T + n) with hB
  have hlow : ∀ r : ℝ≥0, t ≤ r → (r : ℝ) < t + δ / n → ∀ ω,
      M.C₀ - Real.sqrt B ≤ M.If θ r (M.f θ r (η r ω) - n) := by
    intro r h1 h2 ω
    obtain ⟨hr, hrT⟩ := hreg r h1 h2
    have hsq := L34.If_sq M hM θ hr (hy r h1 h2 ω)
    have hηr := hηb r h1 hrT ω
    have hK1η : -K1 ≤ η r ω := le_trans (neg_le_neg (le_max_left _ _)) hηr.1
    have hK1C : -K1 ≤ M.C₀ := by
      have : -K1 ≤ 0 := neg_nonpos.2 (le_max_right _ _); linarith
    have hfm : M.f θ r (-K1) ≤ M.f θ r (η r ω) :=
      (L34.f_strictMonoOn M hM θ hr).monotoneOn (mem_Iic.2 hK1C) (mem_Iic.2 hηr.2) hK1η
    have hfu := hM.f_unif θ r hr 0 ⟨le_rfl, hT0⟩ (-K1) hK1C
    have hρ : M.ρ |(r : ℝ) - 0| ≤ M.ρ M.T := by
      rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg r)]
      exact hM.modulus.mono (mem_Ici.2 r.2) (mem_Ici.2 hT0) hr.2
    have hfC := hM.f_le θ r hr M.C₀ le_rfl
    have h1' : -M.f θ r (-K1) ≤ -M.f θ 0 (-K1) + M.ρ M.T := by
      have := (abs_le.1 hfu).1; linarith
    have hle : M.f θ r M.C₀ - (M.f θ r (η r ω) - n) ≤ -M.f θ 0 (-K1) + M.ρ M.T + n := by
      have : -1 / M.Λ₀ < 0 := div_neg_of_neg_of_pos (by norm_num) hΛ
      linarith
    have hsq' : (M.C₀ - M.If θ r (M.f θ r (η r ω) - n)) ^ 2 ≤ B := by
      rw [hB]
      calc _ ≤ 2 * M.Λ₀ * (M.f θ r M.C₀ - (M.f θ r (η r ω) - n)) := hsq
        _ ≤ _ := by gcongr
    have := Real.le_sqrt_of_sq_le hsq'
    have h5 : M.C₀ - M.If θ r (M.f θ r (η r ω) - n) ≤ Real.sqrt B :=
      le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq')
    linarith
  -- `ηⁿ ≤ η` on `[t, T]`
  have hle : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, ηn r ω ≤ η r ω := by
    intro r h1 h2 ω
    simp only [hηn, shiftEta]
    split_ifs with hc
    · obtain ⟨hr, _⟩ := hreg r hc.1 hc.2
      have hsp := L34.If_spec M hM θ hr (hy r hc.1 hc.2 ω)
      have hηr := hηb r h1 h2 ω
      by_contra hcon
      push_neg at hcon
      have := (L34.f_strictMonoOn M hM θ hr) (mem_Iic.2 hηr.2) (mem_Iic.2 hsp.1) hcon
      rw [hsp.2] at this
      linarith
    · exact le_rfl
  refine ⟨⟨⟨?_, ?_⟩, hZ, hJ, ?_⟩, hle⟩
  · -- progressive measurability
    intro i
    letI : MeasurableSpace Ω := S.filt t i
    have hηi := (hηp i).measurable
    refine Measurable.stronglyMeasurable ?_
    apply measurable_of_Iic
    intro a
    set A : Set (Set.Iic i × Ω) :=
      {p | t ≤ (p.1 : ℝ≥0) ∧ ((p.1 : ℝ≥0) : ℝ) < t + δ / n} with hAdef
    have hs : Measurable fun p : Set.Iic i × Ω => (((p.1 : ℝ≥0)) : ℝ) :=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have hAm : MeasurableSet A := by
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le measurable_const (by fun_prop)
      · exact measurableSet_lt hs measurable_const
    have hg : Measurable fun p : Set.Iic i × Ω =>
        M.f θ ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) - n :=
      (hM.f_meas.comp (measurable_const.prodMk (hs.prodMk hηi))).sub measurable_const
    have key : (fun p : Set.Iic i × Ω => ηn p.1 p.2) ⁻¹' Iic a =
        (A ∩ {p | M.If θ ((p.1 : ℝ≥0) : ℝ) (M.f θ ((p.1 : ℝ≥0) : ℝ) (η p.1 p.2) - n) ≤ a}) ∪
          (Aᶜ ∩ {p | η p.1 p.2 ≤ a}) := by
      ext p
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq,
        hAdef, hηn, shiftEta]
      split_ifs with hc <;> tauto
    rw [key]
    refine MeasurableSet.union ?_ (hAm.compl.inter (measurableSet_le hηi measurable_const))
    refine If_measSet' M θ hM A hAm _ _ hs hg ?_ ?_ a
    · intro p hp; exact (hreg p.1 hp.1 hp.2).1
    · intro p hp; exact hy p.1 hp.1 hp.2 p.2
  · -- bounds
    refine ⟨max K1 (Real.sqrt B - M.C₀), fun r h1 h2 ω => ⟨?_, ?_⟩⟩
    · simp only [hηn, shiftEta]
      split_ifs with hc
      · have := hlow r hc.1 hc.2 ω
        have : -(max K1 (Real.sqrt B - M.C₀)) ≤ -(Real.sqrt B - M.C₀) :=
          neg_le_neg (le_max_right _ _)
        linarith
      · have := (hηb r h1 h2 ω).1
        have : -(max K1 (Real.sqrt B - M.C₀)) ≤ -K :=
          neg_le_neg ((le_max_left K 0).trans (le_max_left _ _))
        linarith
    · exact (hle r h1 h2 ω).trans (hηb r h1 h2 ω).2
  · -- integrability of the drift and the terminal condition
    filter_upwards [hae] with ω ⟨hint, hfin⟩
    set c : ℝ → ℝ := (Ico (t : ℝ) (t + δ / n)).indicator (fun _ => n) with hc
    have hdrift : ∀ r ∈ Icc (t : ℝ) M.T,
        M.drift θ ηn Z ω r = M.drift θ η Z ω r - c r := by
      intro r hr
      have hr0 : (0 : ℝ) ≤ r := le_trans (NNReal.coe_nonneg t) hr.1
      have htr : t ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1
      simp only [Model.drift, hηn, shiftEta, hc, Real.coe_toNNReal _ hr0]
      by_cases h2 : r < t + δ / n
      · have hcond : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := by
          rw [Real.coe_toNNReal _ hr0]; exact ⟨htr, h2⟩
        rw [if_pos ⟨htr, h2⟩, indicator_of_mem (show r ∈ Ico (t : ℝ) (t + δ / n) from ⟨hr.1, h2⟩)]
        have hcond' : t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n := hcond
        have hsp := L34.If_spec M hM θ (y := M.f θ r (η r.toNNReal ω) - n) ⟨hr0, hr.2⟩
          (by
            have := hy r.toNNReal hcond'.1 hcond'.2 ω
            rwa [Real.coe_toNNReal _ hr0] at this)
        rw [hsp.2]
        ring
      · have hcond : ¬ (t ≤ r.toNNReal ∧ ((r.toNNReal : ℝ≥0) : ℝ) < t + δ / n) := by
          rw [Real.coe_toNNReal _ hr0]; tauto
        rw [if_neg (fun h => h2 h.2), indicator_of_notMem (show r ∉ Ico (t : ℝ) (t + δ / n) from
          fun h => h2 h.2)]
        ring
    have hcint : IntegrableOn c (Icc (t : ℝ) M.T) :=
      ((integrableOn_const measure_Ico_lt_top.ne (C := n)).integrable_indicator
        measurableSet_Ico).integrableOn
    have hint' : IntegrableOn (M.drift θ ηn Z ω) (Icc (t : ℝ) M.T) :=
      (hint.sub hcint).congr_fun (fun r hr => (hdrift r hr).symm) measurableSet_Icc
    refine ⟨hint', ?_⟩
    have hci : ∫ r in Icc (t : ℝ) M.T, c r = δ := by
      rw [hc, integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
        setIntegral_const]
      have hsub : Ico (t : ℝ) (t + δ / n) ∩ Icc (t : ℝ) M.T = Ico (t : ℝ) (t + δ / n) :=
        inter_eq_left.2 (fun r hr => ⟨hr.1, by linarith [hr.2]⟩)
      rw [hsub, Real.volume_real_Ico_of_le (by
        have : 0 ≤ δ / n := by positivity
        linarith), smul_eq_mul]
      field_simp
      ring
    have hI : ∫ r in Icc (t : ℝ) M.T, M.drift θ ηn Z ω r =
        (∫ r in Icc (t : ℝ) M.T, M.drift θ η Z ω r) - δ := by
      rw [setIntegral_congr_fun measurableSet_Icc hdrift, integral_sub hint hcint, hci]
    simp only [Model.fwd] at hfin ⊢
    rw [hI]
    linarith

end Q71e
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (t : ℝ≥0) (x δ n : ℝ) (hδ : 0 < δ) (hn : 0 < n) (hδn : (t : ℝ) + δ / n ≤ M.T)
    (η Z J : ℝ≥0 → Ω → ℝ) (hA : M.InAWith S θ t (x + δ) η Z J) :
    M.InAWith S θ t x (fun (r : ℝ≥0) (ω : Ω) => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω) Z J ∧
      ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, (fun (r : ℝ≥0) (ω : Ω) => if t ≤ r ∧ (r : ℝ) < t + δ / n then M.If θ r (M.f θ r (η r ω) - n) else η r ω) r ω ≤ η r ω :=
  DynPrincipalAgent.HJB.Q71e.shift_admissible M θ hM S t x δ n hδ hn hδn η Z J hA
