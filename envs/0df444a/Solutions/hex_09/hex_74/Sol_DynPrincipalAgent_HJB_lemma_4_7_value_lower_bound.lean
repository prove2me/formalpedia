-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_4_7_value_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T20:42:48.13577+00:00
-- url     : https://prove2.me/submissions/35783b4e-ed00-4512-b88a-756f992bff6b

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Theorems.hex_79.hex_b9.Thm_DynPrincipalAgent_HJB_lemma_4_7_girsanov_small_ball
import Theorems.hex_13.hex_25.Thm_DynPrincipalAgent_HJB_lemma_4_7_event_inclusion
import Theorems.hex_87.hex_34.Thm_DynPrincipalAgent_HJB_lemma_4_7_upper_prob
import Theorems.hex_6a.hex_aa.Thm_DynPrincipalAgent_HJB_lemma_4_7_upper_inclusion
import Theorems.hex_37.hex_17.Thm_DynPrincipalAgent_HJB_exp_bounded_unit_mean
import Theorems.hex_0a.hex_17.Thm_DynPrincipalAgent_HJB_lemma_4_7_concat_quitting_time
import Theorems.hex_ba.hex_96.Thm_DynPrincipalAgent_HJB_lemma_4_7_base_contract_preadmissible
import Theorems.hex_bb.hex_43.Thm_DynPrincipalAgent_HJB_lemma_4_7_girsanov_stopped_contract
import Theorems.hex_b9.hex_b7.Thm_DynPrincipalAgent_HJB_preadmissible_stopped_state_progressive
import Theorems.hex_87.hex_73.Thm_DynPrincipalAgent_HJB_two_barrier_gap_continuous
import Theorems.hex_17.hex_b8.Thm_DynPrincipalAgent_HJB_ito_exists_filt
import Definitions.hex_d9.hex_7a.Def_DynPrincipalAgent_HJB_SelfEnforcing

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

namespace DynPrincipalAgent.HJB
namespace StopUr

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

set_option warn.classDefReducibility false in
/-- The σ-algebra `𝓕_{τ+} = {A : A ∩ {τ < s} ∈ 𝓕_s ∀ s}` of an optional time. -/
def tauPlus (𝓕 : Filtration ℝ≥0 mΩ) (τ : Ω → ℝ≥0)
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) : MeasurableSpace Ω where
  MeasurableSet' A := ∀ s, MeasurableSet[𝓕 s] (A ∩ {ω | τ ω < s})
  measurableSet_empty s := by rw [empty_inter]; exact @MeasurableSet.empty _ (𝓕 s)
  measurableSet_compl A hA s := by
    have : Aᶜ ∩ {ω | τ ω < s} = {ω | τ ω < s} \ (A ∩ {ω | τ ω < s}) := by
      ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_setOf_eq, mem_diff]; tauto
    rw [this]; exact (hτ s).diff (hA s)
  measurableSet_iUnion f hf s := by
    rw [iUnion_inter]; exact MeasurableSet.iUnion fun i => hf i s

lemma tauPlus_le {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0}
    (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s}) : tauPlus 𝓕 τ hτ ≤ mΩ := by
  intro A hA
  have : A = ⋃ n : ℕ, A ∩ {ω | τ ω < n} := by
    ext ω
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun h => ⟨_, h, (exists_nat_gt (τ ω)).choose_spec⟩, fun ⟨_, h, _⟩ => h⟩
  rw [this]; exact MeasurableSet.iUnion fun n => 𝓕.le n _ (hA n)

/-- The lower barrier is continuous in time on `[t, T]`. -/
lemma Lund_cont' (h31 : M.A31) (t : ℝ≥0) :
    ContinuousOn (fun s : ℝ≥0 => M.Lund θ s) (Icc t M.T) := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hΛ := h31.Λ₁_pos
  refine ⟨ε / M.Λ₁, div_pos hε hΛ, fun {y} hy hd => ?_⟩
  have hy0 : (y : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, by exact_mod_cast hy.2⟩
  have hs0 : (s : ℝ) ∈ Icc (0 : ℝ) M.T := ⟨NNReal.coe_nonneg _, by exact_mod_cast hs.2⟩
  have hl := h31.Lund_lip θ y hy0 s hs0
  rw [NNReal.dist_eq] at hd
  rw [Real.dist_eq]
  calc |M.Lund θ y - M.Lund θ s| ≤ M.Λ₁ * |(y : ℝ) - s| := hl
    _ < M.Λ₁ * (ε / M.Λ₁) := mul_lt_mul_of_pos_left hd hΛ
    _ = ε := by field_simp

/-- A path continuous on `[t, T']` lies in `(-∞, 0]` at its first entrance time into `(-∞, 0]`,
provided that time is before `T'`. -/
lemma hit_attained_le {Y : ℝ≥0 → Ω → ℝ} {t T' : ℝ≥0} (htT : t ≤ T') {ω : Ω}
    (hc : ContinuousOn (fun s => Y s ω) (Icc t T')) (hlt : hittingBtwn Y (Iic 0) t T' ω < T') :
    Y (hittingBtwn Y (Iic 0) t T' ω) ω ≤ 0 := by
  set h := hittingBtwn Y (Iic 0) t T' ω with hh
  have hth : t ≤ h := le_hittingBtwn htT ω
  by_contra hpos
  push_neg at hpos
  have hcw := hc h ⟨hth, hlt.le⟩
  have hpre : (fun s => Y s ω) ⁻¹' Ioi 0 ∈ 𝓝[Icc t T'] h := hcw (Ioi_mem_nhds hpos)
  obtain ⟨U, hUo, hhU, hUsub⟩ := mem_nhdsWithin.1 hpre
  obtain ⟨u, hu, hUu⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hhU) : U ∈ 𝓝[≥] h)
  have hc' : h < min u T' := lt_min hu hlt
  obtain ⟨j, hj, hjs⟩ := (hittingBtwn_lt_iff (min u T') (min_le_right _ _)).1 hc'
  have hjT : j ≤ T' := hj.2.le.trans (min_le_right _ _)
  have hhj : h ≤ j := hittingBtwn_le_of_mem hj.1 hjT hjs
  have hjU : j ∈ U := hUu ⟨hhj, hj.2.trans_le (min_le_left _ _)⟩
  have := hUsub ⟨hjU, hj.1, hjT⟩
  exact absurd (mem_Iic.1 hjs) (not_le.2 this)


lemma eta36_le_C0 (hM : M.A22) (a : ℝ≥0) (y : ℝ) (n : ℕ) (s : ℝ) : M.eta36 θ a y n s ≤ M.C₀ := by
  unfold Model.eta36
  split_ifs
  · exact mem_Iic.1 (Function.invFun (fun η : Iic M.C₀ => M.f θ s η) (M.f θ s M.C₀ - n)).2
  · exact le_rfl
  · exact hM.C₀_pos.le

/-- A lower bound for a set integral valid without integrability (the junk value is `0`). -/
lemma int_ge_u {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) (hf : ∀ r ∈ Icc a b, -c ≤ f r) :
    -(c * (b - a)) ≤ ∫ r in Icc a b, f r := by
  by_cases hi : IntegrableOn f (Icc a b)
  · have := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne (C := -c)) hi
      measurableSet_Icc hf
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul] at this
    linarith
  · rw [integral_undef hi]; nlinarith

/-- `ω ↦ τ ω ∧ s` is `𝓕_s`-measurable for an optional time `τ`. -/
lemma opt_min_meas {𝓕 : Filtration ℝ≥0 mΩ} {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[𝓕 s] {ω | τ ω < s})
    (s : ℝ≥0) : Measurable[𝓕 s] (fun ω => min (τ ω) s) := by
  refine measurable_of_Iio (mδ := 𝓕 s) fun r => ?_
  by_cases hrs : r ≤ s
  · have : (fun ω => min (τ ω) s) ⁻¹' Iio r = {ω | τ ω < r} := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_setOf_eq, min_lt_iff]
      constructor
      · rintro (h | h)
        · exact h
        · exact absurd (h.trans_le hrs) (lt_irrefl _)
      · exact Or.inl
    rw [this]; exact 𝓕.mono hrs _ (hτ r)
  · have : (fun ω => min (τ ω) s) ⁻¹' Iio r = univ := by
      ext ω; simp only [mem_preimage, mem_Iio, mem_univ, iff_true]
      exact (min_le_right _ _).trans_lt (not_le.1 hrs)
    rw [this]; exact @MeasurableSet.univ _ (𝓕 s)

/-- **Lemma 4.7, (4.14) for the corrected contract (4.13), as a bound on the shortfall.**
Let `t + 2δ ≤ T`, `L̲^θ_t ≤ x ≤ L̲^θ_t + δ`, `x ≤ L̄^θ_t`, and let `g` be bounded by `K` on `[0, T]`
with nondecreasing modulus `ρ₀`. Let `I` be a continuous version of `∫ I^h(θ; s, 1) 1_{[t,T]} dB`.
Then there are an optional time `τ ∈ [t, T − δ]`, a random state `ξ` and `N` such that for every
`n ≥ N` the contract (4.13) (`(C₀, 1)` up to `τ`, then (3.6) from `(τ, ξ)`) lies in `𝒜^θ_{t,x}`
and, for every continuous version `J` of its stochastic integral and every Itô integral `Ĩ` of its
effort, the expected shortfall `E^{θ,Z̃}[(g(t) − P̃)^+]` of its `J₁`-payoff `P̃` (with new-hire value
`g`) is at most `ρ₀(δ) + (Λ₀ + C₀)δ + (2K + (Λ₀ + 2C₀)T)(c₁√δ + c₂√(2δ))`. -/
theorem concat_value_gap (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) :
    ∃ τ : Ω → ℝ≥0, (∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s}) ∧
      (∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ) ∧
      ∃ ξ : Ω → ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        M.InA S θ t x
          (fun s ω => if s ≤ τ ω then M.C₀ else
            if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
          (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) ∧
        ∀ J Ĩ : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J →
          IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0))) Ĩ →
          ∫⁻ ω, ENNReal.ofReal (g t -
            ((∫ r in Icc (t : ℝ) (M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω),
              (M.Ih θ r ((fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) r.toNNReal ω) -
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀) r.toNNReal ω)) +
            (if M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω < M.T then
              g (M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω) else 0)))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ)
              (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0)) Ĩ)
          ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ) +
            ENNReal.ofReal (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
            (ENNReal.ofReal ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
                Real.sqrt δ) +
             ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
                (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) := by
  have hΛ := L34.Λ₀_pos M hM
  have hC := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have htδ1 : t + δ ≤ M.T := by
    have : ((t + δ : ℝ≥0) : ℝ) ≤ M.T := by push_cast; linarith
    exact_mod_cast this
  have htT : t < M.T := lt_of_lt_of_le (lt_add_of_pos_right t hδ) htδ1
  have hδT : δ ≤ M.T := le_trans le_add_self htδ1
  have hTδ : ((M.T - δ : ℝ≥0) : ℝ) = M.T - δ := NNReal.coe_sub hδT
  have htδT : t + δ ≤ M.T - δ := le_tsub_of_add_le_right (by
    have : ((t + δ + δ : ℝ≥0) : ℝ) ≤ M.T := by push_cast; linarith
    exact_mod_cast this)
  obtain ⟨τ, hτo, hτb, hτh, ξ, hξ, N, hN⟩ := lemma_4_7_concat_quitting_time M θ hM h31 S hδ htδ1 hx1 hx2
  have hτT : ∀ ω, τ ω ≤ M.T := fun ω => (hτb ω).2.trans tsub_le_self
  have hb := lemma_4_7_base_contract_preadmissible M θ hM S htT.le
  obtain ⟨ξ', hξ'p, hξ'e⟩ := preadmissible_stopped_state_progressive M θ hM S (x := x) hb hτo (fun ω => (hτb ω).1) hτT
  have hcont := two_barrier_gap_continuous M θ hM h31 S htT.le (x := x) hb
  refine ⟨τ, hτo, hτb, ξ, N, fun n hn => ⟨(hN n hn).1, fun J Ĩ hJ hĨ => ?_⟩⟩
  have hquit := (hN n hn).2 J hJ
  set X := M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) with hX
  set A : ℝ := ρ₀ δ + (M.Λ₀ + M.C₀) * δ with hAdef
  set B : ℝ := 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T with hBdef
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩)
  have hc : 0 ≤ M.Λ₀ + M.C₀ := by linarith
  have hρδ : 0 ≤ ρ₀ δ := by
    have h0 := hgρ t ⟨ht0, by linarith⟩ t ⟨ht0, by linarith⟩
    rw [sub_self, abs_zero, sub_self, abs_zero] at h0
    exact h0.trans (hρ (mem_Ici.2 le_rfl) (mem_Ici.2 hδ'.le) hδ'.le)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  -- the clamped lower barrier, continuous on `ℝ≥0`
  set L' : ℝ≥0 → ℝ := fun a => M.Lund θ ((min a M.T : ℝ≥0) : ℝ) with hL'
  have hL'c : Continuous L' :=
    (Lund_cont' M θ h31 0).comp_continuous (continuous_id.min continuous_const)
      (fun a => ⟨zero_le (a := min a M.T), min_le_right _ _⟩)
  have hL'τ : ∀ ω, L' (τ ω) = M.Lund θ (τ ω) := fun ω => by
    simp only [hL', min_eq_left (hτT ω)]
  -- the good event, `𝓕_{τ+}`-measurable
  set good : Set Ω := {ω | τ ω ≤ t + δ ∧ ξ' ω ≤ L' (τ ω)} with hgood
  have hξs : ∀ s : ℝ≥0, Measurable[S.filt t s] (fun ω => if τ ω < s then ξ' ω else 0) := by
    intro s
    have hm : Measurable[S.filt t s, Subtype.instMeasurableSpace.prod (S.filt t s)]
        (fun ω : Ω => ((⟨s, mem_Iic.2 le_rfl⟩ : Iic s), ω)) :=
      Measurable.prodMk (m := S.filt t s) measurable_const (@measurable_id _ (S.filt t s))
    exact (hξ'p s).measurable.comp hm
  have hgoodm : MeasurableSet[tauPlus (S.filt t) τ hτo] good := by
    show ∀ s, MeasurableSet[S.filt t s] (good ∩ {ω | τ ω < s})
    intro s
    have heq : good ∩ {ω | τ ω < s} = {ω | τ ω < s} ∩ ({ω | min (τ ω) s ≤ t + δ} ∩
        {ω | (if τ ω < s then ξ' ω else 0) ≤ L' (min (τ ω) s)}) := by
      ext ω
      simp only [hgood, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [min_eq_left h3.le, if_pos h3]; exact ⟨h3, h1, h2⟩
      · rintro ⟨h3, h1, h2⟩
        rw [min_eq_left h3.le] at h1 h2; rw [if_pos h3] at h2; exact ⟨⟨h1, h2⟩, h3⟩
    rw [heq]
    exact (hτo s).inter ((measurableSet_le (mδ := S.filt t s) (opt_min_meas hτo s) measurable_const).inter
      (measurableSet_le (mδ := S.filt t s) (hξs s) (hL'c.measurable.comp (opt_min_meas hτo s))))
  set bad : Set Ω := goodᶜ with hbad
  have hbadm' : MeasurableSet[tauPlus (S.filt t) τ hτo] bad := hgoodm.compl
  have hbadm : MeasurableSet bad := tauPlus_le hτo _ hbadm'
  set ηc : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then M.C₀ else
    if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀ with hηc
  set Zc : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then (1 : ℝ) else 0 with hZc
  set hit := M.hitTime θ t x ηc Zc J with hhit
  set P : Ω → ℝ := fun ω => (∫ r in Icc (t : ℝ) (hit ω), (M.Ih θ r (Zc r.toNNReal ω) -
    ηc r.toNNReal ω)) + (if hit ω < M.T then g (hit ω) else 0) with hP
  show ∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ) ≤ _
  have hgt := abs_le.1 (hgK t ⟨ht0, by linarith⟩)
  -- the crude bound, valid on every path
  have hall : ∀ ω, g t - P ω ≤ B := by
    intro ω
    have h1 : (t : ℝ) ≤ hit ω := by exact_mod_cast (le_hittingBtwn htT.le ω : t ≤ hit ω)
    have h2 : (hit ω : ℝ) ≤ M.T := by exact_mod_cast (hittingBtwn_le ω : hit ω ≤ M.T)
    have hint : -((M.Λ₀ + M.C₀) * (hit ω - t)) ≤ ∫ r in Icc (t : ℝ) (hit ω),
        (M.Ih θ r (Zc r.toNNReal ω) - ηc r.toNNReal ω) := by
      refine int_ge_u h1 hc fun r hr => ?_
      have hr0 : (0 : ℝ) ≤ r := ht0.trans hr.1
      have hz : |Zc r.toNNReal ω| ≤ 1 := by
        simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
      have hIh := (abs_le.1 (L25.Ih_bound M θ hM ⟨hr0, hr.2.trans h2⟩ (Zc r.toNNReal ω))).1
      have hη : ηc r.toNNReal ω ≤ M.C₀ := by
        simp only [hηc]; split_ifs
        · exact le_rfl
        · exact eta36_le_C0 M θ hM _ _ _ _
        · exact le_rfl
      have : M.Λ₀ * |Zc r.toNNReal ω| ≤ M.Λ₀ := by nlinarith
      linarith
    have hite : -K ≤ (if hit ω < M.T then g (hit ω) else 0) := by
      split_ifs
      · exact (abs_le.1 (hgK _ ⟨ht0.trans h1, h2⟩)).1
      · linarith
    have : (M.Λ₀ + M.C₀) * (hit ω - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have : 0 ≤ M.C₀ * M.T := mul_nonneg hC.le hT0
    simp only [hP, hBdef]
    nlinarith
  -- the bound on the good event
  have hgoodb : ∀ᵐ ω ∂S.P, ω ∈ good → g t - P ω ≤ A := by
    filter_upwards [hquit, hξ, hξ'e] with ω hq hξω hξ'ω
    rintro ⟨hg1, hg2⟩
    have hξeq : ξ' ω = ξ ω := hξ'ω.trans hξω.1.symm
    rw [hL'τ, hξeq] at hg2
    have hhitω : hit ω = τ ω := by rw [hq, if_pos hg2]
    have hτ1 : (t : ℝ) ≤ τ ω := by exact_mod_cast (hτb ω).1
    have hτ2 : (τ ω : ℝ) ≤ t + δ := by exact_mod_cast hg1
    have hτlt : τ ω < M.T := by
      have : (τ ω : ℝ) ≤ M.T - δ := by rw [← hTδ]; exact_mod_cast (hτb ω).2
      have : (τ ω : ℝ) < M.T := by linarith
      exact_mod_cast this
    have hPω : P ω = (∫ r in Icc (t : ℝ) (τ ω), (M.Ih θ r 1 - M.C₀)) + g (τ ω) := by
      simp only [hP, hhitω, if_pos hτlt]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hZc, hηc, if_pos hle]
    rw [hPω]
    have hint : -((M.Λ₀ + M.C₀) * (τ ω - t)) ≤ ∫ r in Icc (t : ℝ) (τ ω), (M.Ih θ r 1 - M.C₀) := by
      refine int_ge_u hτ1 hc fun r hr => ?_
      have := L25.Ih_bound M θ hM ⟨ht0.trans hr.1, hr.2.trans (by linarith)⟩ 1
      rw [abs_one, mul_one] at this
      linarith [(abs_le.1 this).1]
    have hg := hgρ t ⟨ht0, by linarith⟩ (τ ω) ⟨ht0.trans hτ1, by linarith⟩
    rw [abs_sub_comm (t : ℝ), abs_of_nonneg (by linarith : 0 ≤ (τ ω : ℝ) - t)] at hg
    have hm := hρ (mem_Ici.2 (by linarith : (0 : ℝ) ≤ τ ω - t)) (mem_Ici.2 hδ'.le)
      (by linarith : (τ ω : ℝ) - t ≤ δ)
    have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    simp only [hAdef]
    linarith [(abs_le.1 hg).2]
  have hpt : ∀ᵐ ω ∂S.P, ENNReal.ofReal (g t - P ω) ≤
      ENNReal.ofReal A + ENNReal.ofReal B * bad.indicator 1 ω := by
    filter_upwards [hgoodb] with ω hω
    by_cases hb' : ω ∈ bad
    · rw [indicator_of_mem hb', Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_le_ofReal (hall ω)).trans le_add_self
    · rw [indicator_of_notMem hb', mul_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal (hω (by rw [hbad, mem_compl_iff, not_not] at hb'; exact hb'))
  -- the measures
  have hacT : M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ ≪ S.P :=
    withDensity_absolutelyContinuous _ _
  have hac1 : M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I ≪ S.P :=
    withDensity_absolutelyContinuous _ _
  have hunivT : M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ univ = 1 := by
    rw [Model.girsanov, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine exp_bounded_unit_mean S t M.T htT.le _ Ĩ M.Λ₀ (fun r _ hr ω => ?_) hĨ
    have hz : |Zc r ω| ≤ 1 := by simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
    have hb1 := L25.Ih_bound M θ hM ⟨NNReal.coe_nonneg r, by exact_mod_cast hr⟩ (Zc r ω)
    simp only [Model.alpha]
    have hb2 := mul_le_mul_of_nonneg_left hz hΛ.le
    linarith
  -- the two measures agree on the bad event
  have hfm : Measurable[tauPlus (S.filt t) τ hτo] (bad.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator measurable_const hbadm'
  have hbβ : ∀ s ≤ M.T, ∀ ω : Ω, |M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) s ω| ≤ M.Λ₀ := by
    intro s hs ω
    have := L25.Ih_bound M θ hM ⟨NNReal.coe_nonneg s, by exact_mod_cast hs⟩ 1
    simp only [Model.alpha]; rw [abs_one, mul_one] at this; exact this
  have hH : ∀ s ≤ M.T, ∀ ω, M.alpha (fun _ _ => θ) Zc s ω =
      if s ≤ τ ω then M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) s ω else 0 := by
    intro s hs ω
    simp only [Model.alpha, hZc]
    split_ifs
    · rfl
    · exact L34.Ih_zero M hM θ ⟨NNReal.coe_nonneg s, by exact_mod_cast hs⟩
  have hgs := lemma_4_7_girsanov_stopped_contract M S htT hbβ hI hIc hτo (fun ω => ⟨(hτb ω).1, hτT ω⟩) hH hĨ
    (f := bad.indicator 1) (fun B hB => hfm hB)
  rw [lintegral_indicator_one hbadm, lintegral_indicator_one hbadm] at hgs
  -- the bad event is covered by the small-ball and upper-barrier events
  have hK' : 0 ≤ 1 + M.Λ₁ + 2 * M.Λ₀ := by
    have := h31.Λ₁_pos; have := hM.Λ₀_ge_one; linarith
  have hδT' : (t : ℝ) + δ ≤ M.T := by linarith
  set a : ℝ := 1 / M.Λ₀ - (1 + M.Λ₁ + 2 * M.Λ₀) * δ with hadef
  set SB := {ω | ∀ s ∈ Icc t (t + δ), -((1 + M.Λ₁ + 2 * M.Λ₀) * δ) <
    S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} with hSB
  set U := {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω -
    ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} with hU
  have hsh : ∀ ω, ∀ s : ℝ≥0, t ≤ s → S.shiftB t s ω - S.shiftB t t ω = S.B s ω - S.B t ω := by
    intro ω s hs
    unfold Setting.shiftB
    rw [max_eq_left hs, max_self]; ring
  have hincl : ∀ᵐ ω ∂S.P, ω ∈ bad → ω ∈ SB ∪ U := by
    filter_upwards [hτh, hξ'e, hcont] with ω hτω hξ'ω hcω
    intro hω
    by_cases hpos : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ → 0 < X s ω - M.Lund θ s
    · left
      intro s hs
      have hs2 : (s : ℝ) ≤ t + δ := by exact_mod_cast hs.2
      have := lemma_4_7_event_inclusion M θ hM h31 t δ x hx hδT' (S.shiftB t) ω hpos s hs.1 hs2
      rw [hsh ω s hs.1] at this
      exact this
    · right
      push_neg at hpos
      obtain ⟨s, hts, hsδ, hs0⟩ := hpos
      have hsδ' : s ≤ t + δ := by exact_mod_cast hsδ
      have hsT' : s ≤ M.T - δ := hsδ'.trans htδT
      have hYs : min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω) ∈ Iic 0 :=
        mem_Iic.2 ((min_le_left _ _).trans hs0)
      have hτs : τ ω ≤ s := by
        rw [hτω]; exact hittingBtwn_le_of_mem hts hsT' hYs
      have hτδ : τ ω ≤ t + δ := hτs.trans hsδ'
      have hXτ : M.Lund θ (τ ω) < X (τ ω) ω := by
        have : ¬ (τ ω ≤ t + δ ∧ ξ' ω ≤ L' (τ ω)) := hω
        rw [hL'τ, hξ'ω] at this
        push_neg at this
        exact this hτδ
      have hτlt : τ ω < s := lt_of_le_of_ne hτs (fun h => by rw [h] at hXτ; linarith)
      have hτlt' : hittingBtwn (fun s ω => min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω))
          (Iic 0) t (M.T - δ) ω < M.T - δ := by
        rw [← hτω]; exact lt_of_lt_of_le hτlt hsT'
      have hY := hit_attained_le (le_tsub_of_add_le_right htδ1)
        (hcω.mono (Icc_subset_Icc_right tsub_le_self)) hτlt'
      rw [← hτω] at hY
      have hup : M.Lbar θ (τ ω) ≤ X (τ ω) ω := by
        rcases min_le_iff.1 hY with h | h
        · linarith
        · linarith
      refine ⟨τ ω, ⟨(hτb ω).1, hτδ⟩, ?_⟩
      have := lemma_4_7_upper_inclusion M θ hM h31 t δ x hx hδT' (S.shiftB t) ω (τ ω) (hτb ω).1
        (by exact_mod_cast hτδ) hup
      rw [hsh ω (τ ω) (hτb ω).1] at this
      exact this
  have hsb := lemma_4_7_girsanov_small_ball M θ hM S t δ hδ hδ1 htδ1 I hI _ hK'
  have hapos : M.Λ₀ * δ < a := by simp only [hadef]; nlinarith
  have hu := lemma_4_7_upper_prob M θ hM S t δ hδ htδ1 I hI a hapos
  have hden : a - M.Λ₀ * δ = 1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ := by simp only [hadef]; ring
  rw [hden] at hu
  calc ∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ)
      ≤ ∫⁻ ω, (ENNReal.ofReal A + ENNReal.ofReal B * bad.indicator 1 ω)
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ) := lintegral_mono_ae (hacT.ae_le hpt)
    _ = ENNReal.ofReal A + ENNReal.ofReal B *
          M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ bad := by
        rw [lintegral_add_left measurable_const, lintegral_const, hunivT, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hbadm]
    _ = ENNReal.ofReal A + ENNReal.ofReal B *
          M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I bad := by rw [hgs]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B *
          (M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I SB +
           M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I U) := by
        gcongr
        exact (measure_mono_ae (hac1.ae_le hincl)).trans (measure_union_le _ _)
    _ ≤ _ := by
        gcongr

end StopUr
end DynPrincipalAgent.HJB



open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

set_option linter.unusedSectionVars false

namespace DynPrincipalAgent.HJB
namespace StopW

open StopUr

variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ)
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- `concat_value_gap` for a given switching time `τ`, state `ξ` and index `n`. -/
theorem gap_of (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0))
    {τ : Ω → ℝ≥0} (hτo : ∀ s, MeasurableSet[S.filt t s] {ω | τ ω < s})
    (hτb : ∀ ω, t ≤ τ ω ∧ τ ω ≤ M.T - δ)
    (hτh : τ =ᵐ[S.P] hittingBtwn (fun s ω => min
          (M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω - M.Lund θ s)
          (M.Lbar θ s - M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) s ω))
          (Iic 0) t (M.T - δ))
    {ξ : Ω → ℝ} (hξ : ∀ᵐ ω ∂S.P,
          ξ ω = M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) (τ ω) ω ∧
          M.Lund θ (τ ω) ≤ ξ ω ∧ ξ ω ≤ M.Lbar θ (τ ω)) (n : ℕ)
    (hq : ∀ J : ℝ≥0 → Ω → ℝ, M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J →
          ∀ᵐ ω ∂S.P, M.hitTime θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω =
            if ξ ω ≤ M.Lund θ (τ ω) then τ ω else M.T)
    (J Ĩ : ℝ≥0 → Ω → ℝ) (hJ : M.InAWith S θ t x
            (fun s ω => if s ≤ τ ω then M.C₀ else
              if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J)
    (hĨ : IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ)
            (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0))) Ĩ) :
    ∫⁻ ω, ENNReal.ofReal (g t -
            ((∫ r in Icc (t : ℝ) (M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω),
              (M.Ih θ r ((fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) r.toNNReal ω) -
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀) r.toNNReal ω)) +
            (if M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω < M.T then
              g (M.hitTime θ t x
                (fun s ω => if s ≤ τ ω then M.C₀ else
                  if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀)
                (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0) J ω) else 0)))
            ∂(M.girsanov S t (M.alpha (fun _ _ => θ)
              (fun s ω => if s ≤ τ ω then (1 : ℝ) else 0)) Ĩ)
          ≤ ENNReal.ofReal (ρ₀ δ + (M.Λ₀ + M.C₀) * δ) +
            ENNReal.ofReal (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
            (ENNReal.ofReal ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
                Real.sqrt δ) +
             ENNReal.ofReal (Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
                (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ))) := by
  have hΛ := L34.Λ₀_pos M hM
  have hC := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have htδ1 : t + δ ≤ M.T := by
    have : ((t + δ : ℝ≥0) : ℝ) ≤ M.T := by push_cast; linarith
    exact_mod_cast this
  have htT : t < M.T := lt_of_lt_of_le (lt_add_of_pos_right t hδ) htδ1
  have hδT : δ ≤ M.T := le_trans le_add_self htδ1
  have hTδ : ((M.T - δ : ℝ≥0) : ℝ) = M.T - δ := NNReal.coe_sub hδT
  have htδT : t + δ ≤ M.T - δ := le_tsub_of_add_le_right (by
    have : ((t + δ + δ : ℝ≥0) : ℝ) ≤ M.T := by push_cast; linarith
    exact_mod_cast this)
  have hτT : ∀ ω, τ ω ≤ M.T := fun ω => (hτb ω).2.trans tsub_le_self
  have hb := lemma_4_7_base_contract_preadmissible M θ hM S htT.le
  obtain ⟨ξ', hξ'p, hξ'e⟩ := preadmissible_stopped_state_progressive M θ hM S (x := x) hb hτo (fun ω => (hτb ω).1) hτT
  have hcont := two_barrier_gap_continuous M θ hM h31 S htT.le (x := x) hb
  have hquit := hq J hJ
  set X := M.fwd θ t x (fun _ _ => M.C₀) (fun _ _ => (1 : ℝ)) (S.shiftB t) with hX
  set A : ℝ := ρ₀ δ + (M.Λ₀ + M.C₀) * δ with hAdef
  set B : ℝ := 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T with hBdef
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩)
  have hc : 0 ≤ M.Λ₀ + M.C₀ := by linarith
  have hρδ : 0 ≤ ρ₀ δ := by
    have h0 := hgρ t ⟨ht0, by linarith⟩ t ⟨ht0, by linarith⟩
    rw [sub_self, abs_zero, sub_self, abs_zero] at h0
    exact h0.trans (hρ (mem_Ici.2 le_rfl) (mem_Ici.2 hδ'.le) hδ'.le)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  -- the clamped lower barrier, continuous on `ℝ≥0`
  set L' : ℝ≥0 → ℝ := fun a => M.Lund θ ((min a M.T : ℝ≥0) : ℝ) with hL'
  have hL'c : Continuous L' :=
    (Lund_cont' M θ h31 0).comp_continuous (continuous_id.min continuous_const)
      (fun a => ⟨zero_le (a := min a M.T), min_le_right _ _⟩)
  have hL'τ : ∀ ω, L' (τ ω) = M.Lund θ (τ ω) := fun ω => by
    simp only [hL', min_eq_left (hτT ω)]
  -- the good event, `𝓕_{τ+}`-measurable
  set good : Set Ω := {ω | τ ω ≤ t + δ ∧ ξ' ω ≤ L' (τ ω)} with hgood
  have hξs : ∀ s : ℝ≥0, Measurable[S.filt t s] (fun ω => if τ ω < s then ξ' ω else 0) := by
    intro s
    have hm : Measurable[S.filt t s, Subtype.instMeasurableSpace.prod (S.filt t s)]
        (fun ω : Ω => ((⟨s, mem_Iic.2 le_rfl⟩ : Iic s), ω)) :=
      Measurable.prodMk (m := S.filt t s) measurable_const (@measurable_id _ (S.filt t s))
    exact (hξ'p s).measurable.comp hm
  have hgoodm : MeasurableSet[tauPlus (S.filt t) τ hτo] good := by
    show ∀ s, MeasurableSet[S.filt t s] (good ∩ {ω | τ ω < s})
    intro s
    have heq : good ∩ {ω | τ ω < s} = {ω | τ ω < s} ∩ ({ω | min (τ ω) s ≤ t + δ} ∩
        {ω | (if τ ω < s then ξ' ω else 0) ≤ L' (min (τ ω) s)}) := by
      ext ω
      simp only [hgood, mem_inter_iff, mem_setOf_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        rw [min_eq_left h3.le, if_pos h3]; exact ⟨h3, h1, h2⟩
      · rintro ⟨h3, h1, h2⟩
        rw [min_eq_left h3.le] at h1 h2; rw [if_pos h3] at h2; exact ⟨⟨h1, h2⟩, h3⟩
    rw [heq]
    exact (hτo s).inter ((measurableSet_le (mδ := S.filt t s) (opt_min_meas hτo s) measurable_const).inter
      (measurableSet_le (mδ := S.filt t s) (hξs s) (hL'c.measurable.comp (opt_min_meas hτo s))))
  set bad : Set Ω := goodᶜ with hbad
  have hbadm' : MeasurableSet[tauPlus (S.filt t) τ hτo] bad := hgoodm.compl
  have hbadm : MeasurableSet bad := tauPlus_le hτo _ hbadm'
  set ηc : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then M.C₀ else
    if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) n s else M.C₀ with hηc
  set Zc : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then (1 : ℝ) else 0 with hZc
  set hit := M.hitTime θ t x ηc Zc J with hhit
  set P : Ω → ℝ := fun ω => (∫ r in Icc (t : ℝ) (hit ω), (M.Ih θ r (Zc r.toNNReal ω) -
    ηc r.toNNReal ω)) + (if hit ω < M.T then g (hit ω) else 0) with hP
  show ∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ) ≤ _
  have hgt := abs_le.1 (hgK t ⟨ht0, by linarith⟩)
  -- the crude bound, valid on every path
  have hall : ∀ ω, g t - P ω ≤ B := by
    intro ω
    have h1 : (t : ℝ) ≤ hit ω := by exact_mod_cast (le_hittingBtwn htT.le ω : t ≤ hit ω)
    have h2 : (hit ω : ℝ) ≤ M.T := by exact_mod_cast (hittingBtwn_le ω : hit ω ≤ M.T)
    have hint : -((M.Λ₀ + M.C₀) * (hit ω - t)) ≤ ∫ r in Icc (t : ℝ) (hit ω),
        (M.Ih θ r (Zc r.toNNReal ω) - ηc r.toNNReal ω) := by
      refine int_ge_u h1 hc fun r hr => ?_
      have hr0 : (0 : ℝ) ≤ r := ht0.trans hr.1
      have hz : |Zc r.toNNReal ω| ≤ 1 := by
        simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
      have hIh := (abs_le.1 (L25.Ih_bound M θ hM ⟨hr0, hr.2.trans h2⟩ (Zc r.toNNReal ω))).1
      have hη : ηc r.toNNReal ω ≤ M.C₀ := by
        simp only [hηc]; split_ifs
        · exact le_rfl
        · exact eta36_le_C0 M θ hM _ _ _ _
        · exact le_rfl
      have : M.Λ₀ * |Zc r.toNNReal ω| ≤ M.Λ₀ := by nlinarith
      linarith
    have hite : -K ≤ (if hit ω < M.T then g (hit ω) else 0) := by
      split_ifs
      · exact (abs_le.1 (hgK _ ⟨ht0.trans h1, h2⟩)).1
      · linarith
    have : (M.Λ₀ + M.C₀) * (hit ω - t) ≤ (M.Λ₀ + M.C₀) * M.T :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    have : 0 ≤ M.C₀ * M.T := mul_nonneg hC.le hT0
    simp only [hP, hBdef]
    nlinarith
  -- the bound on the good event
  have hgoodb : ∀ᵐ ω ∂S.P, ω ∈ good → g t - P ω ≤ A := by
    filter_upwards [hquit, hξ, hξ'e] with ω hq hξω hξ'ω
    rintro ⟨hg1, hg2⟩
    have hξeq : ξ' ω = ξ ω := hξ'ω.trans hξω.1.symm
    rw [hL'τ, hξeq] at hg2
    have hhitω : hit ω = τ ω := by rw [hq, if_pos hg2]
    have hτ1 : (t : ℝ) ≤ τ ω := by exact_mod_cast (hτb ω).1
    have hτ2 : (τ ω : ℝ) ≤ t + δ := by exact_mod_cast hg1
    have hτlt : τ ω < M.T := by
      have : (τ ω : ℝ) ≤ M.T - δ := by rw [← hTδ]; exact_mod_cast (hτb ω).2
      have : (τ ω : ℝ) < M.T := by linarith
      exact_mod_cast this
    have hPω : P ω = (∫ r in Icc (t : ℝ) (τ ω), (M.Ih θ r 1 - M.C₀)) + g (τ ω) := by
      simp only [hP, hhitω, if_pos hτlt]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      have hle : r.toNNReal ≤ τ ω := (Real.toNNReal_le_iff_le_coe).2 hr.2
      simp only [hZc, hηc, if_pos hle]
    rw [hPω]
    have hint : -((M.Λ₀ + M.C₀) * (τ ω - t)) ≤ ∫ r in Icc (t : ℝ) (τ ω), (M.Ih θ r 1 - M.C₀) := by
      refine int_ge_u hτ1 hc fun r hr => ?_
      have := L25.Ih_bound M θ hM ⟨ht0.trans hr.1, hr.2.trans (by linarith)⟩ 1
      rw [abs_one, mul_one] at this
      linarith [(abs_le.1 this).1]
    have hg := hgρ t ⟨ht0, by linarith⟩ (τ ω) ⟨ht0.trans hτ1, by linarith⟩
    rw [abs_sub_comm (t : ℝ), abs_of_nonneg (by linarith : 0 ≤ (τ ω : ℝ) - t)] at hg
    have hm := hρ (mem_Ici.2 (by linarith : (0 : ℝ) ≤ τ ω - t)) (mem_Ici.2 hδ'.le)
      (by linarith : (τ ω : ℝ) - t ≤ δ)
    have : (M.Λ₀ + M.C₀) * (τ ω - t) ≤ (M.Λ₀ + M.C₀) * δ :=
      mul_le_mul_of_nonneg_left (by linarith) hc
    simp only [hAdef]
    linarith [(abs_le.1 hg).2]
  have hpt : ∀ᵐ ω ∂S.P, ENNReal.ofReal (g t - P ω) ≤
      ENNReal.ofReal A + ENNReal.ofReal B * bad.indicator 1 ω := by
    filter_upwards [hgoodb] with ω hω
    by_cases hb' : ω ∈ bad
    · rw [indicator_of_mem hb', Pi.one_apply, mul_one]
      exact (ENNReal.ofReal_le_ofReal (hall ω)).trans le_add_self
    · rw [indicator_of_notMem hb', mul_zero, add_zero]
      exact ENNReal.ofReal_le_ofReal (hω (by rw [hbad, mem_compl_iff, not_not] at hb'; exact hb'))
  -- the measures
  have hacT : M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ ≪ S.P :=
    withDensity_absolutelyContinuous _ _
  have hac1 : M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I ≪ S.P :=
    withDensity_absolutelyContinuous _ _
  have hunivT : M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ univ = 1 := by
    rw [Model.girsanov, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine exp_bounded_unit_mean S t M.T htT.le _ Ĩ M.Λ₀ (fun r _ hr ω => ?_) hĨ
    have hz : |Zc r ω| ≤ 1 := by simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
    have hb1 := L25.Ih_bound M θ hM ⟨NNReal.coe_nonneg r, by exact_mod_cast hr⟩ (Zc r ω)
    simp only [Model.alpha]
    have hb2 := mul_le_mul_of_nonneg_left hz hΛ.le
    linarith
  -- the two measures agree on the bad event
  have hfm : Measurable[tauPlus (S.filt t) τ hτo] (bad.indicator (1 : Ω → ℝ≥0∞)) :=
    Measurable.indicator measurable_const hbadm'
  have hbβ : ∀ s ≤ M.T, ∀ ω : Ω, |M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) s ω| ≤ M.Λ₀ := by
    intro s hs ω
    have := L25.Ih_bound M θ hM ⟨NNReal.coe_nonneg s, by exact_mod_cast hs⟩ 1
    simp only [Model.alpha]; rw [abs_one, mul_one] at this; exact this
  have hH : ∀ s ≤ M.T, ∀ ω, M.alpha (fun _ _ => θ) Zc s ω =
      if s ≤ τ ω then M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)) s ω else 0 := by
    intro s hs ω
    simp only [Model.alpha, hZc]
    split_ifs
    · rfl
    · exact L34.Ih_zero M hM θ ⟨NNReal.coe_nonneg s, by exact_mod_cast hs⟩
  have hgs := lemma_4_7_girsanov_stopped_contract M S htT hbβ hI hIc hτo (fun ω => ⟨(hτb ω).1, hτT ω⟩) hH hĨ
    (f := bad.indicator 1) (fun B hB => hfm hB)
  rw [lintegral_indicator_one hbadm, lintegral_indicator_one hbadm] at hgs
  -- the bad event is covered by the small-ball and upper-barrier events
  have hK' : 0 ≤ 1 + M.Λ₁ + 2 * M.Λ₀ := by
    have := h31.Λ₁_pos; have := hM.Λ₀_ge_one; linarith
  have hδT' : (t : ℝ) + δ ≤ M.T := by linarith
  set a : ℝ := 1 / M.Λ₀ - (1 + M.Λ₁ + 2 * M.Λ₀) * δ with hadef
  set SB := {ω | ∀ s ∈ Icc t (t + δ), -((1 + M.Λ₁ + 2 * M.Λ₀) * δ) <
    S.B s ω - S.B t ω - ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} with hSB
  set U := {ω | ∃ s ∈ Icc t (t + δ), a ≤ S.B s ω - S.B t ω -
    ∫ r in Icc (t : ℝ) s, M.Ih θ r 1} with hU
  have hsh : ∀ ω, ∀ s : ℝ≥0, t ≤ s → S.shiftB t s ω - S.shiftB t t ω = S.B s ω - S.B t ω := by
    intro ω s hs
    unfold Setting.shiftB
    rw [max_eq_left hs, max_self]; ring
  have hincl : ∀ᵐ ω ∂S.P, ω ∈ bad → ω ∈ SB ∪ U := by
    filter_upwards [hτh, hξ'e, hcont] with ω hτω hξ'ω hcω
    intro hω
    by_cases hpos : ∀ s : ℝ≥0, t ≤ s → (s : ℝ) ≤ t + δ → 0 < X s ω - M.Lund θ s
    · left
      intro s hs
      have hs2 : (s : ℝ) ≤ t + δ := by exact_mod_cast hs.2
      have := lemma_4_7_event_inclusion M θ hM h31 t δ x hx hδT' (S.shiftB t) ω hpos s hs.1 hs2
      rw [hsh ω s hs.1] at this
      exact this
    · right
      push_neg at hpos
      obtain ⟨s, hts, hsδ, hs0⟩ := hpos
      have hsδ' : s ≤ t + δ := by exact_mod_cast hsδ
      have hsT' : s ≤ M.T - δ := hsδ'.trans htδT
      have hYs : min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω) ∈ Iic 0 :=
        mem_Iic.2 ((min_le_left _ _).trans hs0)
      have hτs : τ ω ≤ s := by
        rw [hτω]; exact hittingBtwn_le_of_mem hts hsT' hYs
      have hτδ : τ ω ≤ t + δ := hτs.trans hsδ'
      have hXτ : M.Lund θ (τ ω) < X (τ ω) ω := by
        have : ¬ (τ ω ≤ t + δ ∧ ξ' ω ≤ L' (τ ω)) := hω
        rw [hL'τ, hξ'ω] at this
        push_neg at this
        exact this hτδ
      have hτlt : τ ω < s := lt_of_le_of_ne hτs (fun h => by rw [h] at hXτ; linarith)
      have hτlt' : hittingBtwn (fun s ω => min (X s ω - M.Lund θ s) (M.Lbar θ s - X s ω))
          (Iic 0) t (M.T - δ) ω < M.T - δ := by
        rw [← hτω]; exact lt_of_lt_of_le hτlt hsT'
      have hY := hit_attained_le (le_tsub_of_add_le_right htδ1)
        (hcω.mono (Icc_subset_Icc_right tsub_le_self)) hτlt'
      rw [← hτω] at hY
      have hup : M.Lbar θ (τ ω) ≤ X (τ ω) ω := by
        rcases min_le_iff.1 hY with h | h
        · linarith
        · linarith
      refine ⟨τ ω, ⟨(hτb ω).1, hτδ⟩, ?_⟩
      have := lemma_4_7_upper_inclusion M θ hM h31 t δ x hx hδT' (S.shiftB t) ω (τ ω) (hτb ω).1
        (by exact_mod_cast hτδ) hup
      rw [hsh ω (τ ω) (hτb ω).1] at this
      exact this
  have hsb := lemma_4_7_girsanov_small_ball M θ hM S t δ hδ hδ1 htδ1 I hI _ hK'
  have hapos : M.Λ₀ * δ < a := by simp only [hadef]; nlinarith
  have hu := lemma_4_7_upper_prob M θ hM S t δ hδ htδ1 I hI a hapos
  have hden : a - M.Λ₀ * δ = 1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ := by simp only [hadef]; ring
  rw [hden] at hu
  calc ∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ)
      ≤ ∫⁻ ω, (ENNReal.ofReal A + ENNReal.ofReal B * bad.indicator 1 ω)
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ) := lintegral_mono_ae (hacT.ae_le hpt)
    _ = ENNReal.ofReal A + ENNReal.ofReal B *
          M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ bad := by
        rw [lintegral_add_left measurable_const, lintegral_const, hunivT, mul_one,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_indicator_one hbadm]
    _ = ENNReal.ofReal A + ENNReal.ofReal B *
          M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I bad := by rw [hgs]
    _ ≤ ENNReal.ofReal A + ENNReal.ofReal B *
          (M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I SB +
           M.girsanov S t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ))) I U) := by
        gcongr
        exact (measure_mono_ae (hac1.ae_le hincl)).trans (measure_union_le _ _)
    _ ≤ _ := by
        gcongr

/-- Clamping a time into `[0, T]`. -/
def clampT (r : ℝ) : ℝ := max 0 (min r M.T)

lemma clampT_mem (r : ℝ) : clampT M r ∈ Icc (0:ℝ) M.T :=
  ⟨le_max_left _ _, max_le (by positivity) (min_le_right _ _)⟩

lemma clampT_eq {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) : clampT M r = r := by
  unfold clampT; rw [min_eq_left hr.2, max_eq_right hr.1]

lemma measurable_clampT : Measurable (clampT M) :=
  measurable_const.max (measurable_id.min measurable_const)

/-- `(s, z) ↦ I^h(θ; s, z)` is jointly measurable after clamping the time into `[0, T]`. -/
lemma Ih_meas (hM : M.A22) : Measurable (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) := by
  refine measurable_of_Iio fun x => ?_
  have hset : (fun p : ℝ × ℝ => M.Ih θ (clampT M p.1) p.2) ⁻¹' Iio x =
      {p : ℝ × ℝ | p.2 < deriv (M.h θ (clampT M p.1)) x} := by
    ext p
    simp only [mem_preimage, mem_Iio, mem_setOf_eq]
    have hs := clampT_mem M p.1
    have hmono := L34.dh_strictMono M hM θ hs
    rw [← hmono.lt_iff_lt, L25.dh_Ih M θ hM hs]
  rw [hset]
  have hdh : Measurable (fun p : ℝ × ℝ => deriv (M.h θ (clampT M p.1)) x) :=
    hM.dh_meas.comp (measurable_const.prodMk (((measurable_clampT M).comp measurable_fst).prodMk
      measurable_const))
  exact measurableSet_lt measurable_snd hdh

/-- A progressive process, clamped to `[0, T]` in time, is jointly measurable. -/
lemma prog_joint' {𝓕 : Filtration ℝ≥0 mΩ} {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive 𝓕 u)
    (T : ℝ≥0) : Measurable (fun p : ℝ × Ω => u (min p.1.toNNReal T) p.2) := by
  have he : Measurable[borel ℝ |>.prod mΩ, Subtype.instMeasurableSpace.prod (𝓕 T)]
      (fun p : ℝ × Ω => ((⟨min p.1.toNNReal T, Set.mem_Iic.2 (min_le_right _ _)⟩ : Set.Iic T), p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact (measurable_real_toNNReal.comp measurable_fst).min measurable_const |>.subtype_mk
    · exact measurable_snd.mono le_rfl (𝓕.le T)
  exact ((hu T).comp_measurable he).measurable

/-- **Lemma 4.7, (4.14), in value-set form.** Under the hypotheses of `concat_value_gap`, if
moreover `s ↦ I^h(θ; s, 0)` is measurable and `g` is measurable, then some value `v` of the
problem `J₁` (with new-hire value `g`) at `(t, x)` satisfies `g(t) − v ≤ ρ₀(δ) + (Λ₀ + C₀)δ + B·(…)`.
The value is attained by the corrected contract (4.13). -/
theorem value_414 (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (hIh0 : Measurable fun s : ℝ => M.Ih θ s 0)
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ) (hgm : Measurable g)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) :
    ∃ v ∈ M.valSetWith S g θ t x, g t - v ≤ ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
      (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
        ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ +
          Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ)) := by
  have hΛ := L34.Λ₀_pos M hM
  have hC := hM.C₀_pos
  have hT0 : (0 : ℝ) ≤ M.T := NNReal.coe_nonneg _
  have ht0 : (0 : ℝ) ≤ t := NNReal.coe_nonneg _
  have hδ' : (0 : ℝ) < δ := by exact_mod_cast hδ
  have htδ1 : t + δ ≤ M.T := by
    have : ((t + δ : ℝ≥0) : ℝ) ≤ M.T := by push_cast; linarith
    exact_mod_cast this
  have htT : t < M.T := lt_of_lt_of_le (lt_add_of_pos_right t hδ) htδ1
  have htT' : (t : ℝ) ≤ M.T := by exact_mod_cast htT.le
  obtain ⟨τ, hτo, hτb, hτh, ξ, hξ, N, hN⟩ :=
    lemma_4_7_concat_quitting_time M θ hM h31 S hδ htδ1 hx1 hx2
  have hτT : ∀ ω, τ ω ≤ M.T := fun ω => (hτb ω).2.trans tsub_le_self
  obtain ⟨J, hJ⟩ := (hN N le_rfl).1
  have hq := (hN N le_rfl).2
  set Zc : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then (1 : ℝ) else 0 with hZc
  set ηc : ℝ≥0 → Ω → ℝ := fun s ω => if s ≤ τ ω then M.C₀ else
    if (s : ℝ) ≤ M.T then M.eta36 θ (τ ω) (ξ ω) N s else M.C₀ with hηc
  have hηp := hJ.1.1
  obtain ⟨Kη, hηb⟩ := hJ.1.2
  have hZp := hJ.2.1.1
  have hZj := prog_joint' hZp M.T
  have hηj := prog_joint' hηp M.T
  -- the effort of the contract and its Itô integral
  have hZ0 : ∀ s : ℝ≥0, M.T < s → ∀ ω, Zc s ω = 0 := fun s hs ω => by
    simp only [hZc]; rw [if_neg (not_le.2 ((hτT ω).trans_lt hs))]
  have hφprog : IsStronglyProgressive (S.filt t) (startAt t (M.alpha (fun _ _ => θ) Zc)) := by
    intro i
    have hZi : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => Zc p.1 p.2) := (hZp i).measurable
    have hc : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => ((p.1 : ℝ≥0) : ℝ)) :=
      measurable_coe_nnreal_real.comp (measurable_subtype_coe.comp measurable_fst)
    have h1 : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => M.Ih θ (clampT M ((p.1 : ℝ≥0) : ℝ)) (Zc p.1 p.2)) :=
      (Ih_meas M θ hM).comp (hc.prodMk hZi)
    have h2 : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => M.Ih θ ((p.1 : ℝ≥0) : ℝ) 0) := hIh0.comp hc
    have hs1 : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | t ≤ (p.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have hs2 : MeasurableSet[Subtype.instMeasurableSpace.prod (S.filt t i)]
        {p : Iic i × Ω | ((p.1 : ℝ≥0) : ℝ) ≤ M.T} := measurableSet_le hc measurable_const
    have hψ : Measurable[Subtype.instMeasurableSpace.prod (S.filt t i)]
        (fun p : Iic i × Ω => if t ≤ (p.1 : ℝ≥0) then
          (if ((p.1 : ℝ≥0) : ℝ) ≤ M.T then M.Ih θ (clampT M ((p.1 : ℝ≥0) : ℝ)) (Zc p.1 p.2)
            else M.Ih θ ((p.1 : ℝ≥0) : ℝ) 0) else 0) :=
      Measurable.ite hs1 (Measurable.ite hs2 h1 h2) measurable_const
    have heq : (fun p : Iic i × Ω => startAt t (M.alpha (fun _ _ => θ) Zc) p.1 p.2) =
        fun p : Iic i × Ω => if t ≤ (p.1 : ℝ≥0) then
          (if ((p.1 : ℝ≥0) : ℝ) ≤ M.T then M.Ih θ (clampT M ((p.1 : ℝ≥0) : ℝ)) (Zc p.1 p.2)
            else M.Ih θ ((p.1 : ℝ≥0) : ℝ) 0) else 0 := by
      funext p
      simp only [startAt, Model.alpha]
      split_ifs with h1 h2
      · rw [clampT_eq M ⟨NNReal.coe_nonneg _, h2⟩]
      · rw [hZ0 p.1 (by exact_mod_cast (not_le.1 h2)) p.2]
      · rfl
    rw [heq]
    exact hψ.stronglyMeasurable
  have hφL2 : L2F (S.filt t) S.P M.T (startAt t (M.alpha (fun _ _ => θ) Zc)) := by
    refine ⟨hφprog, ?_⟩
    have hb : ∀ ω, ∫⁻ s in Icc (0 : ℝ) M.T, ‖startAt t (M.alpha (fun _ _ => θ) Zc) s.toNNReal ω‖ₑ ^ 2
        ≤ ∫⁻ s in Icc (0 : ℝ) M.T, ENNReal.ofReal M.Λ₀ ^ 2 := by
      intro ω
      refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
      have hs' : ((s.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) M.T := by
        rw [Real.coe_toNNReal _ hs.1]; exact hs
      have hz : |Zc s.toNNReal ω| ≤ 1 := by
        simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
      have hb1 := L25.Ih_bound M θ hM hs' (Zc s.toNNReal ω)
      have hb2 := mul_le_mul_of_nonneg_left hz hΛ.le
      have hle : |startAt t (M.alpha (fun _ _ => θ) Zc) s.toNNReal ω| ≤ M.Λ₀ := by
        simp only [startAt, Model.alpha]
        split_ifs
        · linarith
        · rw [abs_zero]; exact hΛ.le
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hle
    have hfin : ∫⁻ s in Icc (0 : ℝ) M.T, ENNReal.ofReal M.Λ₀ ^ 2 < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (by simp) measure_Icc_lt_top
    have := S.isProb
    calc ∫⁻ ω, ∫⁻ s in Icc (0 : ℝ) M.T,
          ‖startAt t (M.alpha (fun _ _ => θ) Zc) s.toNNReal ω‖ₑ ^ 2 ∂volume ∂S.P
        ≤ ∫⁻ _ω, (∫⁻ s in Icc (0 : ℝ) M.T, ENNReal.ofReal M.Λ₀ ^ 2) ∂S.P := lintegral_mono hb
      _ < ⊤ := by rw [lintegral_const, measure_univ, mul_one]; exact hfin
  obtain ⟨Ĩ, hĨ⟩ := ito_exists_filt S t M.T _ hφL2
    (fun s hs ω => by simp only [startAt, if_neg (not_le.2 hs)])
  have hgap := gap_of M θ hM h31 S t δ hδ hδ1 htδ hδs I hI hIc x hx1 hx hx2 g ρ₀ K hgK hgρ hρ
    hτo hτb hτh hξ N hq J Ĩ hJ hĨ
  set hit := M.hitTime θ t x ηc Zc J with hhit
  set F : Ω → ℝ → ℝ := fun ω r => M.Ih θ r (Zc r.toNNReal ω) - ηc r.toNNReal ω with hF
  set P : Ω → ℝ := fun ω => (∫ r in Icc (t : ℝ) (hit ω), F ω r) +
    (if hit ω < M.T then g (hit ω) else 0) with hP
  set Q := M.girsanov S t (M.alpha (fun _ _ => θ) Zc) Ĩ with hQ
  have hacQ : Q ≪ S.P := withDensity_absolutelyContinuous _ _
  have hQuniv : Q univ = 1 := by
    rw [hQ, Model.girsanov, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine exp_bounded_unit_mean S t M.T htT.le _ Ĩ M.Λ₀ (fun r _ hr ω => ?_) hĨ
    have hz : |Zc r ω| ≤ 1 := by
      simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
    have hb1 := L25.Ih_bound M θ hM ⟨NNReal.coe_nonneg r, by exact_mod_cast hr⟩ (Zc r ω)
    simp only [Model.alpha]
    have hb2 := mul_le_mul_of_nonneg_left hz hΛ.le
    linarith
  haveI hQfin : IsFiniteMeasure Q := ⟨by rw [hQuniv]; exact ENNReal.one_lt_top⟩
  -- bounds on the running reward
  set C1 : ℝ := M.Λ₀ + |Kη| + M.C₀ with hC1
  have hFb : ∀ ω, ∀ r ∈ Icc (t : ℝ) M.T, ‖F ω r‖ ≤ C1 := by
    intro ω r hr
    have hr0 : (0 : ℝ) ≤ r := ht0.trans hr.1
    have htr : t ≤ r.toNNReal := by
      rw [← Real.toNNReal_coe (r := t)]; exact Real.toNNReal_le_toNNReal hr.1
    have hrT : r.toNNReal ≤ M.T := by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    have hz : |Zc r.toNNReal ω| ≤ 1 := by
      simp only [hZc]; split_ifs <;> simp only [abs_one, abs_zero, le_refl, zero_le_one]
    have hb1 := L25.Ih_bound M θ hM ⟨hr0, hr.2⟩ (Zc r.toNNReal ω)
    have hb2 := mul_le_mul_of_nonneg_left hz hΛ.le
    have hη := hηb r.toNNReal htr hrT ω
    have hK1 : -|Kη| ≤ -Kη := neg_le_neg (le_abs_self Kη)
    simp only [hF, Real.norm_eq_abs]
    rw [abs_le]; constructor <;> linarith [abs_le.1 hb1, abs_nonneg Kη]
  -- a jointly measurable version of the running reward
  set Fh : ℝ × Ω → ℝ := fun q => M.Ih θ (clampT M q.1) (Zc (min q.1.toNNReal M.T) q.2) -
    ηc (min q.1.toNNReal M.T) q.2 with hFh
  have hFhm : Measurable Fh :=
    ((Ih_meas M θ hM).comp (measurable_fst.prodMk hZj)).sub hηj
  have hFeq : ∀ ω, ∀ r ∈ Icc (t : ℝ) M.T, F ω r = Fh (r, ω) := by
    intro ω r hr
    have hr0 : (0 : ℝ) ≤ r := ht0.trans hr.1
    have hrT : r.toNNReal ≤ M.T := by
      rw [← Real.toNNReal_coe (r := M.T)]; exact Real.toNNReal_le_toNNReal hr.2
    simp only [hF, hFh, min_eq_left hrT, clampT_eq M ⟨hr0, hr.2⟩]
  have hInt1 : ∀ ω, IntegrableOn (F ω) (Icc (t : ℝ) M.T) := by
    intro ω
    haveI : IsFiniteMeasure (volume.restrict (Icc (t : ℝ) M.T)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
    refine Integrable.of_bound ?_ C1 ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun r hr => hFb ω r hr))
    refine (hFhm.comp (measurable_id.prodMk (measurable_const (a := ω)))).aestronglyMeasurable.congr
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun r hr => ?_))
    exact (hFeq ω r hr).symm
  -- measurability of `τ` and of a progressive version `ξ'` of the stopped state
  have hτm : Measurable τ := measurable_of_Iio fun s => (S.filt t).le s _ (hτo s)
  have hbase := lemma_4_7_base_contract_preadmissible M θ hM S htT.le
  obtain ⟨ξ', hξ'p, hξ'e⟩ := preadmissible_stopped_state_progressive M θ hM S (x := x) hbase hτo
    (fun ω => (hτb ω).1) hτT
  have hξ'm : Measurable ξ' := by
    have hm : Measurable[S.filt t (M.T + 1), Subtype.instMeasurableSpace.prod (S.filt t (M.T + 1))]
        (fun ω : Ω => ((⟨M.T + 1, mem_Iic.2 le_rfl⟩ : Iic (M.T + 1)), ω)) :=
      Measurable.prodMk (m := S.filt t (M.T + 1)) measurable_const
        (@measurable_id _ (S.filt t (M.T + 1)))
    have h1 := ((hξ'p (M.T + 1)).measurable.comp hm).mono ((S.filt t).le _) le_rfl
    convert h1 using 1
    funext ω
    simp only [Function.comp]
    rw [if_pos (lt_of_le_of_lt (hτT ω) (lt_add_one _))]
  set L' : ℝ≥0 → ℝ := fun a => M.Lund θ ((min a M.T : ℝ≥0) : ℝ) with hL'
  have hL'c : Continuous L' :=
    (Lund_cont' M θ h31 0).comp_continuous (continuous_id.min continuous_const)
      (fun a => ⟨zero_le (a := min a M.T), min_le_right _ _⟩)
  set hh : Ω → ℝ≥0 := fun ω => if ξ' ω ≤ L' (τ ω) then τ ω else M.T with hhh
  have hhm : Measurable hh :=
    Measurable.ite (measurableSet_le hξ'm (hL'c.measurable.comp hτm)) hτm measurable_const
  have hhT : ∀ ω, (hh ω : ℝ) ≤ M.T := fun ω => by
    simp only [hhh]; split_ifs
    · exact_mod_cast hτT ω
    · exact le_rfl
  have hht : ∀ ω, (t : ℝ) ≤ hh ω := fun ω => by
    simp only [hhh]; split_ifs
    · exact_mod_cast (hτb ω).1
    · exact htT'
  -- a measurable version of the payoff
  set Ph : Ω → ℝ := fun ω => (∫ r in Icc (t : ℝ) M.T, (if r ≤ (hh ω : ℝ) then Fh (r, ω) else 0)) +
    (if hh ω < M.T then g (hh ω) else 0) with hPh
  have hPhm : Measurable Ph := by
    have hG0 : Measurable (fun q : Ω × ℝ => if q.2 ≤ (hh q.1 : ℝ) then Fh (q.2, q.1) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd
        (measurable_coe_nnreal_real.comp (hhm.comp measurable_fst)))
        (hFhm.comp measurable_swap) measurable_const
    have h1 := (StronglyMeasurable.integral_prod_right (ν := volume.restrict (Icc (t : ℝ) M.T))
      (f := fun ω r => if r ≤ (hh ω : ℝ) then Fh (r, ω) else 0) hG0.stronglyMeasurable).measurable
    have h2 : Measurable (fun ω => if hh ω < M.T then g (hh ω) else 0) :=
      Measurable.ite (measurableSet_lt hhm measurable_const)
        (hgm.comp (measurable_coe_nnreal_real.comp hhm)) measurable_const
    exact h1.add h2
  have hPeq : P =ᵐ[S.P] Ph := by
    filter_upwards [hq J hJ, hξ, hξ'e] with ω hqω hξω hξ'ω
    have hξeq : ξ' ω = ξ ω := hξ'ω.trans hξω.1.symm
    have hL'τ : L' (τ ω) = M.Lund θ (τ ω) := by simp only [hL', min_eq_left (hτT ω)]
    have hhit : hit ω = hh ω := by
      simp only [hhh, hξeq, hL'τ]; exact hqω
    have hind : (∫ r in Icc (t : ℝ) M.T, (if r ≤ (hh ω : ℝ) then Fh (r, ω) else 0)) =
        ∫ r in Icc (t : ℝ) M.T, (Icc (t : ℝ) (hh ω)).indicator (fun r => Fh (r, ω)) r := by
      refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
      by_cases h : r ≤ (hh ω : ℝ)
      · rw [if_pos h, indicator_of_mem (show r ∈ Icc (t : ℝ) (hh ω) from ⟨hr.1, h⟩)]
      · rw [if_neg h, indicator_of_notMem (show r ∉ Icc (t : ℝ) (hh ω) from fun h' => h h'.2)]
    have hint : (∫ r in Icc (t : ℝ) (hit ω), F ω r) =
        ∫ r in Icc (t : ℝ) M.T, (if r ≤ (hh ω : ℝ) then Fh (r, ω) else 0) := by
      rw [hind, setIntegral_indicator measurableSet_Icc, Icc_inter_Icc, max_self,
        min_eq_right (hhT ω), hhit]
      exact setIntegral_congr_fun measurableSet_Icc fun r hr => hFeq ω r ⟨hr.1, hr.2.trans (hhT ω)⟩
    simp only [hP, hPh]
    rw [hint, hhit]
  have hC1 : 0 ≤ C1 := by simp only [hC1]; positivity
  have hK : 0 ≤ K := (abs_nonneg _).trans (hgK 0 ⟨le_rfl, hT0⟩)
  have hInt2 : Integrable P Q := by
    refine Integrable.of_bound (hPhm.aestronglyMeasurable.congr (hacQ.ae_le hPeq.symm))
      (C1 * M.T + K) (Eventually.of_forall fun ω => ?_)
    have h1 : (t : ℝ) ≤ hit ω := by exact_mod_cast (le_hittingBtwn htT.le ω : t ≤ hit ω)
    have h2 : (hit ω : ℝ) ≤ M.T := by exact_mod_cast (hittingBtwn_le ω : hit ω ≤ M.T)
    have hn1 := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top
      (fun r (hr : r ∈ Icc (t : ℝ) (hit ω)) => hFb ω r ⟨hr.1, hr.2.trans h2⟩)
    rw [Real.volume_real_Icc_of_le h1] at hn1
    have hn2 : ‖(if hit ω < M.T then g (hit ω) else 0)‖ ≤ K := by
      split_ifs
      · exact hgK _ ⟨ht0.trans h1, h2⟩
      · rw [norm_zero]; exact hK
    have : C1 * ((hit ω : ℝ) - t) ≤ C1 * M.T := mul_le_mul_of_nonneg_left (by linarith) hC1
    calc ‖P ω‖ ≤ ‖∫ r in Icc (t : ℝ) (hit ω), F ω r‖ + ‖(if hit ω < M.T then g (hit ω) else 0)‖ :=
          norm_add_le _ _
      _ ≤ C1 * M.T + K := by linarith
  refine ⟨∫ ω, P ω ∂Q, ⟨ηc, Zc, J, Ĩ, hJ, hĨ, Eventually.of_forall hInt1, hInt2, rfl⟩, ?_⟩
  have hΛ1 := h31.Λ₁_pos
  have hd2 : 0 < 1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ := by linarith
  have hρδ : 0 ≤ ρ₀ δ := by
    have h0 := hgρ t ⟨ht0, by linarith⟩ t ⟨ht0, by linarith⟩
    rw [sub_self, abs_zero, sub_self, abs_zero] at h0
    exact h0.trans (hρ (mem_Ici.2 le_rfl) (mem_Ici.2 hδ'.le) hδ'.le)
  set A : ℝ := ρ₀ δ + (M.Λ₀ + M.C₀) * δ with hA
  set B : ℝ := 2 * K + (M.Λ₀ + 2 * M.C₀) * M.T with hB
  set p1 : ℝ := (2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) *
    Real.sqrt δ with hp1
  set p2 : ℝ := Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
    (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ) with hp2
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hp10 : 0 ≤ p1 := by positivity
  have hp20 : 0 ≤ p2 := div_nonneg (by positivity) hd2.le
  have hbound : ∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂Q ≤ ENNReal.ofReal (A + B * (p1 + p2)) := by
    rw [ENNReal.ofReal_add hA0 (mul_nonneg hB0 (add_nonneg hp10 hp20)),
      ENNReal.ofReal_mul hB0, ENNReal.ofReal_add hp10 hp20]
    exact hgap
  have hint : Integrable (fun ω => g t - P ω) Q := (integrable_const (g t)).sub hInt2
  have h1 : ∫ ω, (g t - P ω) ∂Q = g t - ∫ ω, P ω ∂Q := by
    rw [integral_sub (integrable_const (g t)) hInt2, integral_const, measureReal_def, hQuniv,
      ENNReal.toReal_one, one_smul]
  have h2 : ∫ ω, (g t - P ω) ∂Q ≤ (∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂Q).toReal := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    exact sub_le_self _ ENNReal.toReal_nonneg
  have h3 : (∫⁻ ω, ENNReal.ofReal (g t - P ω) ∂Q).toReal ≤ A + B * (p1 + p2) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hbound
  linarith

end StopW
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) {Ω : Type} [mΩ : MeasurableSpace Ω] (hM : M.A22) (h31 : M.A31) (S : Setting Ω) (t δ : ℝ≥0) (hδ : 0 < δ)
    (hδ1 : (δ : ℝ) ≤ 1) (htδ : (t : ℝ) + 2 * δ ≤ M.T)
    (hδs : (1 + M.Λ₁ + 3 * M.Λ₀) * δ < 1 / M.Λ₀)
    (I : ℝ≥0 → Ω → ℝ)
    (hI : IsItoIntegral (S.filt t) S.P M.T S.B
      (startAt t (M.alpha (fun _ _ => θ) (fun _ _ => (1 : ℝ)))) I)
    (hIc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => I s ω) (Icc t M.T))
    (hIh0 : Measurable fun s : ℝ => M.Ih θ s 0)
    (x : ℝ) (hx1 : M.Lund θ t ≤ x) (hx : x ≤ M.Lund θ t + δ) (hx2 : x ≤ M.Lbar θ t)
    (g ρ₀ : ℝ → ℝ) (K : ℝ) (hgm : Measurable g)
    (hgK : ∀ s ∈ Icc (0 : ℝ) M.T, |g s| ≤ K)
    (hgρ : ∀ s ∈ Icc (0 : ℝ) M.T, ∀ s' ∈ Icc (0 : ℝ) M.T, |g s - g s'| ≤ ρ₀ |s - s'|)
    (hρ : MonotoneOn ρ₀ (Ici 0)) :
    ∃ v ∈ M.valSetWith S g θ t x, g t - v ≤ ρ₀ δ + (M.Λ₀ + M.C₀) * δ +
      (2 * K + (M.Λ₀ + 2 * M.C₀) * M.T) *
        ((2 * ((1 + M.Λ₁ + 2 * M.Λ₀) + M.Λ₀) + 2 * Real.exp (2 * M.Λ₀ ^ 2)) * Real.sqrt δ +
          Real.exp (M.Λ₀ ^ 2 * M.T / 2) * Real.sqrt (2 * δ) /
            (1 / M.Λ₀ - (1 + M.Λ₁ + 3 * M.Λ₀) * δ)) :=
  DynPrincipalAgent.HJB.StopW.value_414 M θ hM h31 S t δ hδ hδ1 htδ hδs I hI hIc hIh0 x hx1 hx hx2 g ρ₀ K hgm hgK hgρ hρ
