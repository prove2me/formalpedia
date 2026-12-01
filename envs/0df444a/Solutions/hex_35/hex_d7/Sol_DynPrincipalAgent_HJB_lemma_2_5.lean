-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_2_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:31:36.594248+00:00
-- url     : https://prove2.me/submissions/f7ea113c-d4a7-4dd3-8487-195dc9f00d8d

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_fd.hex_73.Def_DynPrincipalAgent_HJB_Viscosity
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting
import Theorems.hex_33.hex_ca.Thm_DynPrincipalAgent_HJB_girsanov_bmo_mean_zero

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
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

open L34

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)

lemma dh_bounds (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    |a| / M.Λ₀ ≤ |deriv (M.h θ s) a| ∧ |deriv (M.h θ s) a| ≤ M.Λ₀ * |a| := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  -- g(a) = Λ₀ a - h'(a) and k(a) = h'(a) - a/Λ₀ are monotone
  have hg : Monotone (fun a => M.Λ₀ * a - deriv (M.h θ s) a) := by
    apply monotone_of_deriv_nonneg
    · exact ((differentiable_id.const_mul _).sub hd2)
    · intro y
      have h1 : HasDerivAt (fun a => M.Λ₀ * a - deriv (M.h θ s) a)
          (M.Λ₀ * 1 - deriv (deriv (M.h θ s)) y) y :=
        ((hasDerivAt_id y).const_mul M.Λ₀).sub (hd2 y).hasDerivAt
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).2]
  have hk : Monotone (fun a => deriv (M.h θ s) a - a / M.Λ₀) := by
    apply monotone_of_deriv_nonneg
    · exact hd2.sub (differentiable_id.div_const _)
    · intro y
      have h1 : HasDerivAt (fun a => deriv (M.h θ s) a - a / M.Λ₀)
          (deriv (deriv (M.h θ s)) y - 1 / M.Λ₀) y :=
        (hd2 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
      rw [h1.deriv]; linarith [(hM.h_deriv2 θ s hs y).1]
  have h0 := dh_zero M hM θ hs
  rcases le_total 0 a with ha | ha
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : 0 ≤ a / M.Λ₀ := div_nonneg ha hΛ.le
    rw [abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · have g1 := hg ha
    have k1 := hk ha
    simp only [h0, mul_zero, sub_zero, zero_div] at g1 k1
    have : a / M.Λ₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg ha hΛ.le
    rw [abs_of_nonpos ha, abs_of_nonpos (by linarith)]
    have e : -a / M.Λ₀ = -(a / M.Λ₀) := by ring
    rw [e]
    constructor <;> nlinarith

lemma dh_surj (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    ∃ a, deriv (M.h θ s) a = z := by
  have hΛ := Λ₀_pos M hM
  have hcont : Continuous (deriv (M.h θ s)) := (hM.h_diff θ s hs).2.continuous
  have hmono := dh_strictMono M hM θ hs
  have h0 := dh_zero M hM θ hs
  -- at a = Λ₀ |z| the derivative is ≥ |z|, at a = -Λ₀ |z| it is ≤ -|z|
  have hp : z ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
    have := (dh_bounds M θ hM hs (M.Λ₀ * |z|)).1
    have hpos : 0 ≤ deriv (M.h θ s) (M.Λ₀ * |z|) := by
      rw [← h0]; exact hmono.monotone (by positivity)
    rw [abs_of_nonneg hpos, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [le_abs_self z]
  have hn : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ z := by
    have := (dh_bounds M θ hM hs (-(M.Λ₀ * |z|))).1
    have hneg : deriv (M.h θ s) (-(M.Λ₀ * |z|)) ≤ 0 := by
      rw [← h0]; exact hmono.monotone (by
        have : 0 ≤ M.Λ₀ * |z| := by positivity
        linarith)
    rw [abs_of_nonpos hneg, abs_neg, abs_of_nonneg (by positivity),
      mul_div_cancel_left₀ _ hΛ.ne'] at this
    linarith [neg_abs_le z]
  have hle : -(M.Λ₀ * |z|) ≤ M.Λ₀ * |z| := by
    have : 0 ≤ M.Λ₀ * |z| := by positivity
    linarith
  obtain ⟨a, -, ha⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨hn, hp⟩
  exact ⟨a, ha⟩

lemma dh_Ih (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    deriv (M.h θ s) (M.Ih θ s z) = z :=
  Function.invFun_eq (dh_surj M θ hM hs z)

lemma Ih_bound (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    |M.Ih θ s z| ≤ M.Λ₀ * |z| := by
  have hΛ := Λ₀_pos M hM
  have := (dh_bounds M θ hM hs (M.Ih θ s z)).1
  rw [dh_Ih M θ hM hs z, div_le_iff₀ hΛ] at this
  linarith

lemma h_lower (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (a : ℝ) :
    a ^ 2 / (2 * M.Λ₀) ≤ M.h θ s a := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, hd2⟩ := hM.h_diff θ s hs
  set ψ : ℝ → ℝ := fun a => M.h θ s a - a ^ 2 / (2 * M.Λ₀) with hψ
  have hψd : ∀ y, HasDerivAt ψ (deriv (M.h θ s) y - y / M.Λ₀) y := by
    intro y
    have h2 : HasDerivAt (fun a => a ^ 2 / (2 * M.Λ₀)) (2 * y ^ 1 * 1 / (2 * M.Λ₀)) y := by
      simpa using ((hasDerivAt_id y).pow 2).div_const (2 * M.Λ₀)
    have : M.Λ₀ ≠ 0 := hΛ.ne'
    exact ((hd1 y).hasDerivAt.sub h2).congr_deriv (by field_simp)
  have hcont : Continuous ψ := continuous_iff_continuousAt.2 fun y => (hψd y).continuousAt
  have hdiff : Differentiable ℝ ψ := fun y => (hψd y).differentiableAt
  have hψ0 : ψ 0 = 0 := by simp [ψ, hM.h_zero θ s hs]
  have hb := fun y => dh_bounds M θ hM hs y
  have key : 0 ≤ ψ a := by
    rcases le_total 0 a with ha | ha
    · have hm : MonotoneOn ψ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Ici] at hy
        rw [(hψd y).deriv]
        have hy0 : 0 ≤ y := le_of_lt hy
        have hpos : 0 ≤ deriv (M.h θ s) y := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonneg hy0, abs_of_nonneg hpos] at this
        linarith
      have := hm (le_refl (0:ℝ)) ha ha
      rwa [hψ0] at this
    · have hm : AntitoneOn ψ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hcont.continuousOn
          hdiff.differentiableOn
        intro y hy
        rw [interior_Iic] at hy
        rw [(hψd y).deriv]
        have hy0 : y ≤ 0 := le_of_lt hy
        have hneg : deriv (M.h θ s) y ≤ 0 := by
          rw [← dh_zero M hM θ hs]; exact (dh_strictMono M hM θ hs).monotone hy0
        have := (hb y).1
        rw [abs_of_nonpos hy0, abs_of_nonpos hneg] at this
        have e : -y / M.Λ₀ = -(y / M.Λ₀) := by ring
        linarith
      have := hm ha (le_refl (0:ℝ)) ha
      rwa [hψ0] at this
  simp only [ψ] at key
  linarith

/-- `|z|² ≤ 2 Λ₀³ h(I^h(z))`. -/
lemma z_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) (z : ℝ) :
    z ^ 2 ≤ 2 * M.Λ₀ ^ 3 * M.h θ s (M.Ih θ s z) := by
  have hΛ := Λ₀_pos M hM
  set a := M.Ih θ s z
  have h1 := (dh_bounds M θ hM hs a).2
  rw [dh_Ih M θ hM hs z] at h1
  have h2 := h_lower M θ hM hs a
  have h3 : z ^ 2 ≤ M.Λ₀ ^ 2 * a ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg z) h1
    rw [← sq_abs z, ← sq_abs a]; nlinarith [sq_abs z, sq_abs a]
  rw [div_le_iff₀ (by positivity)] at h2
  nlinarith

/-- `C₀ - η ≤ Λ₀ (f(C₀) - f(η))` for `η ≤ C₀`. -/
lemma C₀_sub_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    M.C₀ - η ≤ M.Λ₀ * (M.f θ s M.C₀ - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  obtain ⟨hd1, -⟩ := hM.f_diff θ s hs
  have hm : MonotoneOn (fun y => M.f θ s y - y / M.Λ₀) (Iic M.C₀) := by
    have hd : ∀ y, HasDerivAt (fun y => M.f θ s y - y / M.Λ₀) (deriv (M.f θ s) y - 1 / M.Λ₀) y :=
      fun y => (hd1 y).hasDerivAt.sub ((hasDerivAt_id y).div_const M.Λ₀)
    apply monotoneOn_of_deriv_nonneg (convex_Iic _)
      (continuous_iff_continuousAt.2 fun y => (hd y).continuousAt).continuousOn
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    intro y hy
    rw [interior_Iic] at hy
    rw [(hd y).deriv]
    linarith [hM.f_deriv_ge θ s hs y (le_of_lt hy)]
  have := hm hη (le_refl M.C₀) hη
  simp only at this
  have e : (M.C₀ - η) = M.Λ₀ * (M.C₀ / M.Λ₀ - η / M.Λ₀) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hΛ.le

/-- `η² ≤ (2 C₀² + 4 Λ₀)(1 - f(η))` for `η ≤ C₀`. -/
lemma eta_sq_le (hM : M.A22) {s : ℝ} (hs : s ∈ Icc (0:ℝ) M.T) {η : ℝ} (hη : η ≤ M.C₀) :
    η ^ 2 ≤ (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 - M.f θ s η) := by
  have hΛ := Λ₀_pos M hM
  have hq := f_quad M hM θ hs hη
  have hfC := hM.f_le θ s hs M.C₀ le_rfl
  have hfη := hM.f_le θ s hs η hη
  have : 0 < 1 / M.Λ₀ := by positivity
  have e : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
  have h1 : (M.C₀ - η) ^ 2 ≤ 2 * M.Λ₀ * (- M.f θ s η) := by
    have : (M.C₀ - η) ^ 2 / (2 * M.Λ₀) ≤ - M.f θ s η := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h2 : η ^ 2 ≤ 2 * M.C₀ ^ 2 + 2 * (M.C₀ - η) ^ 2 := by nlinarith [sq_nonneg (M.C₀ + (M.C₀ - η))]
  have h3 : 0 ≤ 2 * M.C₀ ^ 2 := by positivity
  nlinarith

end L25
end DynPrincipalAgent.HJB


open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace DynPrincipalAgent.HJB
namespace L25

section Paths
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- Joint measurability of a progressive process, read on real times in `[0, T]`. -/
lemma prog_joint {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) :
    StronglyMeasurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact (hu T).comp_measurable he

lemma min_toNNReal {T : ℝ≥0} {r : ℝ} (hr : r ≤ T) : min r.toNNReal T = r.toNNReal :=
  min_eq_left (Real.toNNReal_le_iff_le_coe.2 hr)

lemma path_aesm {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) (a : ℝ) (ω : Ω) :
    AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)) := by
  have h1 : StronglyMeasurable (fun r : ℝ => u (min r.toNNReal T) ω) :=
    (prog_joint hu T).comp_measurable (measurable_id.prodMk measurable_const)
  refine h1.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  exact Filter.Eventually.of_forall fun r hr => by simp only [min_toNNReal hr.2]

/-- A progressive process with `E ∫ₐᵀ |u|² < ∞` has a.s. square-integrable paths on `[a, T]`. -/
lemma ae_lintegral_lt_top {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) (T : ℝ≥0) (a : ℝ)
    (hfin : ∫⁻ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume ∂P ≠ ⊤) :
    ∀ᵐ ω ∂P, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
  have hm : Measurable (fun ω => ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume) := by
    have := ((prog_joint hu T).measurable.enorm.pow_const 2)
    exact (this.comp measurable_swap).lintegral_prod_right'
  have heq : ∀ ω, ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume =
      ∫⁻ r in Icc a T, ‖u (min r.toNNReal T) ω‖ₑ ^ 2 ∂volume := fun ω =>
    setLIntegral_congr_fun measurableSet_Icc fun r hr => by simp only [min_toNNReal hr.2]
  simp_rw [heq] at hfin ⊢
  exact ae_lt_top hm hfin

lemma memLp_path {u : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {a : ℝ} {ω : Ω}
    (hm : AEStronglyMeasurable (fun r : ℝ => u r.toNNReal ω) (volume.restrict (Icc a T)))
    (hfin : ∫⁻ r in Icc a T, ‖u r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤) :
    MemLp (fun r : ℝ => u r.toNNReal ω) 2 (volume.restrict (Icc a T)) := by
  refine ⟨hm, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa using hfin

end Paths

section Core
open L34
variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω)

lemma Lbar_eq_int' {a : ℝ} (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

theorem core (hM : M.A22) (t : ℝ≥0) (x : ℝ) (ht : t < M.T) (hx : x ≤ M.Lbar θ t)
    (η Z : ℝ≥0 → Ω → ℝ) (hA : M.InA S θ t x η Z) (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I) :
    (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
        ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
      ≤ ENNReal.ofReal ((2 * M.Λ₀ ^ 3 + M.Λ₀) * (M.Lbar θ t - x))) ∧
    (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal ((η r.toNNReal ω) ^ 2)
        ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
      ≤ ENNReal.ofReal ((2 * M.C₀ ^ 2 + 4 * M.Λ₀) * ((M.T : ℝ) - t - x))) := by
  have hΛ := Λ₀_pos M hM
  have := S.isProb
  have htT : (t:ℝ) ≤ M.T := by exact_mod_cast ht.le
  have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
  obtain ⟨J, ⟨hηprog, Kη, hηb⟩, ⟨hZprog, K, hK⟩, hSI, hae⟩ := hA
  set α := M.alpha (fun _ _ => θ) Z with hαdef
  have hmem : ∀ r : ℝ, r ∈ Icc (t:ℝ) M.T → r ∈ Icc (0:ℝ) M.T :=
    fun r hr => ⟨le_trans ht0 hr.1, hr.2⟩
  have hαr : ∀ r : ℝ, 0 ≤ r → ∀ ω, α r.toNNReal ω = M.Ih θ r (Z r.toNNReal ω) := by
    intro r hr ω
    simp only [hαdef, Model.alpha, Real.coe_toNNReal r hr]
  have hηr : ∀ r : ℝ, r ∈ Icc (t:ℝ) M.T → ∀ ω, η r.toNNReal ω ≤ M.C₀ := by
    intro r hr ω
    refine (hηb r.toNNReal ?_ ?_ ω).2
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (le_trans ht0 hr.1)]; exact hr.1
    · exact Real.toNNReal_le_iff_le_coe.2 hr.2
  -- the Girsanov child
  have hdom : ∀ r : ℝ≥0, t ≤ r → r ≤ M.T → ∀ ω, |α r ω| ≤ max K M.Λ₀ * |Z r ω| := by
    intro r htr hrT ω
    have := Ih_bound M θ hM ⟨NNReal.coe_nonneg r, by exact_mod_cast hrT⟩ (Z r ω)
    calc |α r ω| = |M.Ih θ r (Z r ω)| := rfl
      _ ≤ M.Λ₀ * |Z r ω| := this
      _ ≤ max K M.Λ₀ * |Z r ω| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hbmo : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T → ∀ A : Set Ω, MeasurableSet[S.filt t s] A →
      ∫⁻ ω in A, ∫⁻ r in Icc (s : ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ENNReal.ofReal (max K M.Λ₀) * S.P A := by
    intro s h1 h2 A hA
    exact le_trans (hK s h1 h2 A hA)
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  obtain ⟨hQprob, hMint, hMzero⟩ := girsanov_bmo_mean_zero S t M.T ht.le Z α J I (max K M.Λ₀)
    hbmo hdom hSI.1 hI
  set Q := M.girsanov S t α I with hQdef
  have hQ : Q = S.P.withDensity fun ω => ENNReal.ofReal (Real.exp
      (I M.T ω - I t ω - (1 / 2) * ∫ r in Icc (t : ℝ) M.T, (α r.toNNReal ω) ^ 2)) := rfl
  rw [← hQ] at hQprob hMint hMzero
  have hQP : Q ≪ S.P := by rw [hQ]; exact withDensity_absolutelyContinuous _ _
  set Mart : Ω → ℝ := fun ω => J M.T ω - J t ω - ∫ r in Icc (t : ℝ) M.T, Z r.toNNReal ω * α r.toNNReal ω
    with hMart
  set g : Ω → ℝ → ℝ := fun ω r => M.h θ r (α r.toNNReal ω) - M.f θ r (η r.toNNReal ω) with hg
  have hgnn : ∀ ω, ∀ r ∈ Icc (t:ℝ) M.T, 0 ≤ g ω r := by
    intro ω r hr
    have h1 := hM.h_nonneg θ r (hmem r hr) (α r.toNNReal ω)
    have h2 := hM.f_le θ r (hmem r hr) _ (hηr r hr ω)
    have : 0 < 1 / M.Λ₀ := by positivity
    have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
    simp only [hg]; linarith
  -- a.s. square integrability of Z
  have hZfin : ∀ᵐ ω ∂S.P, ∫⁻ r in Icc (t:ℝ) M.T, ‖Z r.toNNReal ω‖ₑ ^ 2 ∂volume < ⊤ := by
    have := hK t le_rfl ht.le Set.univ MeasurableSet.univ
    rw [Measure.restrict_univ] at this
    refine ae_lintegral_lt_top hZprog M.T t (ne_top_of_le_ne_top ?_ this)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hαprog := hI.1.1
  -- the key a.s. identity
  have hkey : ∀ᵐ ω ∂S.P, IntegrableOn (g ω) (Icc (t:ℝ) M.T) ∧
      ∫ r in Icc (t:ℝ) M.T, g ω r = -x - Mart ω := by
    filter_upwards [hZfin, hae] with ω hω ⟨hdrift, hfwd⟩
    have hZm := path_aesm hZprog M.T t ω
    have hZL := memLp_path hZm hω
    have hαm : AEStronglyMeasurable (fun r : ℝ => α r.toNNReal ω) (volume.restrict (Icc (t:ℝ) M.T)) := by
      refine (path_aesm hαprog M.T t ω).congr ?_
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun r hr => ?_
      have : t ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (le_trans ht0 hr.1)]; exact hr.1
      simp [startAt, this]
    have hZα : IntegrableOn (fun r => Z r.toNNReal ω * α r.toNNReal ω) (Icc (t:ℝ) M.T) := by
      refine Integrable.mono' (hZL.integrable_sq.const_mul M.Λ₀) (hZm.mul hαm) ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun r hr => ?_
      rw [Real.norm_eq_abs, abs_mul, hαr r (le_trans ht0 hr.1) ω]
      have := Ih_bound M θ hM (hmem r hr) (Z r.toNNReal ω)
      calc |Z r.toNNReal ω| * |M.Ih θ r (Z r.toNNReal ω)|
          ≤ |Z r.toNNReal ω| * (M.Λ₀ * |Z r.toNNReal ω|) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = M.Λ₀ * Z r.toNNReal ω ^ 2 := by rw [← sq_abs (Z r.toNNReal ω)]; ring
    have hdeq : ∀ r ∈ Icc (t:ℝ) M.T, M.drift θ η Z ω r =
        Z r.toNNReal ω * α r.toNNReal ω - g ω r := by
      intro r hr
      simp only [Model.drift, Model.H, hg, hαr r (le_trans ht0 hr.1) ω]
      ring
    have hgeq : EqOn (g ω) (fun r => Z r.toNNReal ω * α r.toNNReal ω - M.drift θ η Z ω r)
        (Icc (t:ℝ) M.T) := fun r hr => by
      show g ω r = Z r.toNNReal ω * α r.toNNReal ω - M.drift θ η Z ω r
      rw [hdeq r hr]; ring
    have hgi : IntegrableOn (g ω) (Icc (t:ℝ) M.T) :=
      (hZα.sub hdrift).congr_fun (fun r hr => (hgeq hr).symm) measurableSet_Icc
    refine ⟨hgi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Icc hgeq, integral_sub hZα hdrift]
    unfold Model.fwd at hfwd
    simp only [hMart]
    linarith
  -- E^Q ∫ g = -x
  have hEg : ∫⁻ ω, ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (g ω r) ∂volume ∂Q =
      ENNReal.ofReal (-x) := by
    have h1 : ∀ᵐ ω ∂Q, ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (g ω r) ∂volume =
        ENNReal.ofReal (-x - Mart ω) := by
      filter_upwards [hQP.ae_le hkey] with ω ⟨hgi, hgint⟩
      rw [← hgint, ofReal_integral_eq_lintegral_ofReal hgi]
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      exact Filter.Eventually.of_forall fun r hr => hgnn ω r hr
    rw [lintegral_congr_ae h1]
    have hint : Integrable (fun ω => -x - Mart ω) Q := (integrable_const _).sub hMint
    have hnn : 0 ≤ᵐ[Q] fun ω => -x - Mart ω := by
      filter_upwards [hQP.ae_le hkey] with ω ⟨hgi, hgint⟩
      rw [← hgint]
      exact setIntegral_nonneg measurableSet_Icc fun r hr => hgnn ω r hr
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_sub (integrable_const _) hMint,
      hMzero, integral_const]
    simp
  -- ∫ -f(C₀) = -L̄
  have hfC : ∀ r ∈ Icc (t:ℝ) M.T, M.f θ r M.C₀ ≤ 0 := by
    intro r hr
    have := hM.f_le θ r (hmem r hr) M.C₀ le_rfl
    have : 0 < 1 / M.Λ₀ := by positivity
    have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
    linarith
  have hLbar : ∫⁻ ω, ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (- M.f θ r M.C₀) ∂volume ∂Q =
      ENNReal.ofReal (- M.Lbar θ t) := by
    have hi := intOn_fC₀ M θ hM ht0 le_rfl
    have : ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (- M.f θ r M.C₀) ∂volume =
        ENNReal.ofReal (- M.Lbar θ t) := by
      have h0 := ofReal_integral_eq_lintegral_ofReal hi.neg (by
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        exact Filter.Eventually.of_forall fun r hr => by
          simp only [Pi.zero_apply, Pi.neg_apply]; linarith [hfC r hr])
      simp only [Pi.neg_apply] at h0
      rw [← h0, integral_neg, ← Lbar_eq_int' M θ htT]
    rw [this, lintegral_const, measure_univ, mul_one]
  have hLnn : 0 ≤ - M.Lbar θ t := by
    rw [Lbar_eq_int' M θ htT, neg_nonneg]
    exact setIntegral_nonpos measurableSet_Icc hfC
  have hfmeas : Measurable (fun r => ENNReal.ofReal (- M.f θ r M.C₀)) :=
    ((f_meas_s M θ hM).neg).ennreal_ofReal
  constructor
  · -- first estimate
    have hpt : ∀ ω, ∀ r ∈ Icc (t:ℝ) M.T,
        ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ≤
          ENNReal.ofReal (2 * M.Λ₀ ^ 3 + M.Λ₀) *
            ENNReal.ofReal (M.f θ r M.C₀ + g ω r) := by
      intro ω r hr
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := z_sq_le M θ hM (hmem r hr) (Z r.toNNReal ω)
      have h2 := C₀_sub_le M θ hM (hmem r hr) (hηr r hr ω)
      have h3 := hM.h_nonneg θ r (hmem r hr) (α r.toNNReal ω)
      have h4 : 0 ≤ M.f θ r M.C₀ - M.f θ r (η r.toNNReal ω) := by
        have := (f_strictMonoOn M hM θ (hmem r hr)).monotoneOn (hηr r hr ω) (le_refl M.C₀)
          (hηr r hr ω)
        linarith
      rw [← hαr r (le_trans ht0 hr.1) ω] at h1
      simp only [hg]
      have : 0 ≤ M.Λ₀ ^ 3 := by positivity
      nlinarith
    have hsplit : ∀ ω, ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (g ω r) ∂volume =
        ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (M.f θ r M.C₀ + g ω r) ∂volume +
        ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (- M.f θ r M.C₀) ∂volume := by
      intro ω
      rw [← lintegral_add_right _ hfmeas]
      refine setLIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have h1 : 0 ≤ M.f θ r M.C₀ + g ω r := by
        have h3 := hM.h_nonneg θ r (hmem r hr) (α r.toNNReal ω)
        have := (f_strictMonoOn M hM θ (hmem r hr)).monotoneOn (hηr r hr ω) (le_refl M.C₀)
          (hηr r hr ω)
        simp only [hg]; linarith
      rw [← ENNReal.ofReal_add h1 (by linarith [hfC r hr])]
      ring_nf
    have hA : ∫⁻ ω, ∫⁻ r in Icc (t:ℝ) M.T, ENNReal.ofReal (M.f θ r M.C₀ + g ω r) ∂volume ∂Q =
        ENNReal.ofReal (M.Lbar θ t - x) := by
      have := hEg
      simp_rw [hsplit] at this
      rw [lintegral_add_right _ measurable_const, hLbar] at this
      rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top this, ← ENNReal.ofReal_sub _ hLnn]
      ring_nf
    calc ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
          ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω) ∂volume ∂Q
        ≤ ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal (2 * M.Λ₀ ^ 3 + M.Λ₀) *
            ENNReal.ofReal (M.f θ r M.C₀ + g ω r) ∂volume ∂Q :=
          lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc (hpt ω)
      _ = ENNReal.ofReal (2 * M.Λ₀ ^ 3 + M.Λ₀) * ENNReal.ofReal (M.Lbar θ t - x) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rw [hA]
      _ = ENNReal.ofReal ((2 * M.Λ₀ ^ 3 + M.Λ₀) * (M.Lbar θ t - x)) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  · -- second estimate
    have hpt : ∀ ω, ∀ r ∈ Icc (t:ℝ) M.T,
        ENNReal.ofReal ((η r.toNNReal ω) ^ 2) ≤
          ENNReal.ofReal (2 * M.C₀ ^ 2 + 4 * M.Λ₀) * (1 + ENNReal.ofReal (g ω r)) := by
      intro ω r hr
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (hgnn ω r hr),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h1 := eta_sq_le M θ hM (hmem r hr) (hηr r hr ω)
      have h3 := hM.h_nonneg θ r (hmem r hr) (α r.toNNReal ω)
      have h5 : 0 ≤ 2 * M.C₀ ^ 2 + 4 * M.Λ₀ := by positivity
      simp only [hg]
      nlinarith
    calc ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal ((η r.toNNReal ω) ^ 2) ∂volume ∂Q
        ≤ ∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal (2 * M.C₀ ^ 2 + 4 * M.Λ₀) *
            (1 + ENNReal.ofReal (g ω r)) ∂volume ∂Q :=
          lintegral_mono fun ω => setLIntegral_mono' measurableSet_Icc (hpt ω)
      _ = ENNReal.ofReal (2 * M.C₀ ^ 2 + 4 * M.Λ₀) *
            (ENNReal.ofReal ((M.T:ℝ) - t) + ENNReal.ofReal (-x)) := by
          simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp_rw [lintegral_add_left measurable_const]
          rw [hEg]
          simp [Real.volume_Icc]
      _ = ENNReal.ofReal ((2 * M.C₀ ^ 2 + 4 * M.Λ₀) * ((M.T : ℝ) - t - x)) := by
          rw [← ENNReal.ofReal_add (by linarith) (by
            have : x ≤ 0 := le_trans hx (by linarith [hLnn])
            linarith), ← ENNReal.ofReal_mul (by positivity)]
          ring_nf

end Core

theorem lemma25 : ∀ (T : ℝ≥0) (C₀ Λ₀ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * (M.Lbar θ t - x))) ∧
        (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal ((η r.toNNReal ω) ^ 2)
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * ((M.T : ℝ) - t - x))) := by
  intro T C₀ Λ₀
  refine ⟨2 * |Λ₀| ^ 3 + |Λ₀| + (2 * C₀ ^ 2 + 4 * |Λ₀|) + 1, by positivity, ?_⟩
  intro Θ _ M hT hC hΛ hM Ω _ S θ t x ht hx η Z hA I hI
  obtain ⟨h1, h2⟩ := core M θ S hM t x ht hx η Z hA I hI
  have hΛp := L34.Λ₀_pos M hM
  have habs : |Λ₀| = M.Λ₀ := by rw [← hΛ]; exact abs_of_pos hΛp
  rw [habs, ← hC]
  have htT : (t:ℝ) < M.T := by exact_mod_cast ht
  have hLnn : M.Lbar θ t ≤ 0 := by
    rw [Lbar_eq_int' M θ htT.le]
    refine setIntegral_nonpos measurableSet_Icc fun r hr => ?_
    have := hM.f_le θ r ⟨le_trans (NNReal.coe_nonneg t) hr.1, hr.2⟩ M.C₀ le_rfl
    have : 0 < 1 / M.Λ₀ := by positivity
    have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
    linarith
  have hd1 : 0 ≤ M.Lbar θ t - x := by linarith
  have hd2 : 0 ≤ (M.T:ℝ) - t - x := by linarith
  have hc0 : 0 ≤ M.C₀ ^ 2 := sq_nonneg _
  have hc3 : 0 ≤ M.Λ₀ ^ 3 := by positivity
  refine ⟨h1.trans (ENNReal.ofReal_le_ofReal ?_), h2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hd1
  · exact mul_le_mul_of_nonneg_right (by nlinarith) hd2

end L25
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution : ∀ (T : ℝ≥0) (C₀ Λ₀ : ℝ), ∃ C : ℝ, 0 < C ∧
    ∀ {Θ : Type} [MeasurableSpace Θ] (M : Model Θ), M.T = T → M.C₀ = C₀ → M.Λ₀ = Λ₀ → M.A22 →
    ∀ {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (x : ℝ),
      t < M.T → x ≤ M.Lbar θ t →
      ∀ η Z : ℝ≥0 → Ω → ℝ, M.InA S θ t x η Z →
      ∀ I : ℝ≥0 → Ω → ℝ,
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I →
        (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T,
            ENNReal.ofReal ((Z r.toNNReal ω) ^ 2 + M.C₀ - η r.toNNReal ω)
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * (M.Lbar θ t - x))) ∧
        (∫⁻ ω, ∫⁻ r in Icc (t : ℝ) M.T, ENNReal.ofReal ((η r.toNNReal ω) ^ 2)
            ∂volume ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)
          ≤ ENNReal.ofReal (C * ((M.T : ℝ) - t - x))) :=
  DynPrincipalAgent.HJB.L25.lemma25
