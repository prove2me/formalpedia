-- Prove2me | solution 1 for DynPrincipalAgent.HJB.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:17:42.804219+00:00
-- url     : https://prove2.me/submissions/841d0b60-3c6b-4d32-acde-8367e98a3338

import Mathlib
import Definitions.hex_ad.hex_3f.Def_Peng1990_SMP_Stochastic
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model
import Definitions.hex_fd.hex_73.Def_DynPrincipalAgent_HJB_Viscosity
import Definitions.hex_4a.hex_b9.Def_DynPrincipalAgent_HJB_Controls
import Definitions.hex_58.hex_f9.Def_DynPrincipalAgent_HJB_Quitting
import Theorems.hex_fa.hex_75.Thm_DynPrincipalAgent_HJB_itoIntegral_zero_ae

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

namespace DynPrincipalAgent.HJB
namespace L34

section Stoch
variable {Ω : Type} [mΩ : MeasurableSpace Ω]

lemma prog_det (𝓕 : Filtration ℝ≥0 mΩ) (g : ℝ → ℝ) (hg : Measurable g) :
    IsStronglyProgressive 𝓕 (fun s (_ : Ω) => g s) := by
  intro i
  exact ((hg.comp (measurable_coe_nnreal_real.comp measurable_subtype_coe)).comp
    measurable_fst).stronglyMeasurable

/-- The zero simple integrand on `[0, T]`. -/
noncomputable def zeroSI (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) :
    SimpleIntegrand 𝓕 P T where
  r := 1
  t := ![0, T]
  mono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  start := by simp
  finish := by simp
  ξ := fun _ _ => 0
  meas := fun _ => stronglyMeasurable_const
  sq := fun _ => by simp

lemma zeroSI_eval (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    (zeroSI 𝓕 P T).eval s ω = 0 := by
  simp [SimpleIntegrand.eval, zeroSI]

lemma zeroSI_integral (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0) (W : ℝ≥0 → Ω → ℝ)
    (u : ℝ≥0) (ω : Ω) : (zeroSI 𝓕 P T).integral W u ω = 0 := by
  simp [SimpleIntegrand.integral, zeroSI]

lemma isItoIntegral_zero (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω) (T : ℝ≥0)
    (W : ℝ≥0 → Ω → ℝ) : IsItoIntegral 𝓕 P T W (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨⟨isStronglyProgressive_const 𝓕 (0:ℝ), by simp⟩, stronglyAdapted_const 𝓕 (0:ℝ),
    fun _ => zeroSI 𝓕 P T, ?_, ?_⟩
  · simp [zeroSI_eval]
  · intro u _
    simp [zeroSI_integral]

lemma startAt_zero (t : ℝ≥0) : startAt t (fun (_ : ℝ≥0) (_ : Ω) => (0:ℝ)) = fun _ _ => 0 := by
  funext s ω; simp [startAt]


/-- (stub) The continuous version of the Itô integral of the zero process is a.s. constant. -/
lemma zero_J (S : Setting Ω) (t T : ℝ≥0) (J : ℝ≥0 → Ω → ℝ)
    (hJ : IsItoIntegral (S.filt t) S.P T S.B (fun _ _ => 0) J)
    (hc : ∀ᵐ ω ∂S.P, ContinuousOn (fun s => J s ω) (Icc t T)) :
    ∀ᵐ ω ∂S.P, ∀ s : ℝ≥0, t ≤ s → s ≤ T → J s ω = J t ω := by
  filter_upwards [DynPrincipalAgent.HJB.itoIntegral_zero_ae S t T J hJ hc] with ω h s hts hsT
  rw [h s hts hsT, h t le_rfl (le_trans hts hsT)]

end Stoch

section Assembly
variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ)

lemma Lbar_eq_int (hM : M.A22) {a : ℝ} (ha : 0 ≤ a) (haT : a ≤ M.T) :
    M.Lbar θ a = ∫ r in Icc a M.T, M.f θ r M.C₀ := by
  unfold Model.Lbar
  rw [intervalIntegral.integral_of_le haT, integral_Icc_eq_integral_Ioc]

lemma Lbar_split (hM : M.A22) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M.T) :
    M.Lbar θ a = (∫ r in Icc a b, M.f θ r M.C₀) + M.Lbar θ b := by
  unfold Model.Lbar
  have h1 : IntervalIntegrable (fun r => M.f θ r M.C₀) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (intOn_fC₀ M θ hM ha hb)
  have h2 : IntervalIntegrable (fun r => M.f θ r M.C₀) volume b M.T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb).2 (intOn_fC₀ M θ hM (le_trans ha hab) le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

lemma n_eps (hn : 0 < n) : (n:ℝ) * eps M θ t x n = M.Lbar θ t - x := by
  unfold eps; field_simp

variable {Ω : Type} [mΩ : MeasurableSpace Ω] (S : Setting Ω)

lemma isAP_eta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    M.IsAP S t (fun s _ => M.eta36 θ t x n s) := by
  refine ⟨prog_det _ _ (eta_measurable M θ t x n hM hε), |M.C₀| + Real.sqrt (2 * M.Λ₀ * n), ?_⟩
  intro s hts hsT ω
  have h1 : (t:ℝ) ≤ s := by exact_mod_cast hts
  have h2 : (s:ℝ) ≤ M.T := by exact_mod_cast hsT
  refine ⟨?_, eta_le M θ t x n hM hε h1 h2⟩
  have := eta_ge M θ t x n hM hε h1 h2
  linarith [neg_abs_le M.C₀]

lemma isAA_zero : M.IsAA S t (fun _ _ => 0) := by
  refine ⟨isStronglyProgressive_const _ (0:ℝ), 0, ?_⟩
  intro s _ _ A _
  simp

lemma isStochInt_zero : M.IsStochInt S t (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨?_, Filter.Eventually.of_forall fun ω => continuousOn_const⟩
  rw [startAt_zero]
  exact isItoIntegral_zero _ _ _ _

lemma drift_eq (hM : M.A22) {r : ℝ} (hr : r ∈ Icc (0:ℝ) M.T) (ω : Ω) :
    M.drift θ (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ω r = M.f θ r (M.eta36 θ t x n r) := by
  unfold Model.drift
  simp only
  rw [Real.coe_toNNReal r hr.1, H_zero M hM θ hr, add_zero]

/-- The forward process of the deterministic contract, when the stochastic integral is constant. -/
lemma fwd_eq (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T)
    (J : ℝ≥0 → Ω → ℝ) (ω : Ω) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ M.T) (hJ : J s ω = J t ω) :
    M.fwd θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) J s ω =
      x - (∫ r in Icc (t:ℝ) s, M.f θ r M.C₀) + n * (min (s:ℝ) (t + eps M θ t x n) - t) := by
  have h1 : (t:ℝ) ≤ s := by exact_mod_cast hts
  have h2 : (s:ℝ) ≤ M.T := by exact_mod_cast hsT
  unfold Model.fwd
  rw [hJ, sub_self, add_zero]
  have : ∫ r in Icc (t:ℝ) s, M.drift θ (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ω r =
      ∫ r in Icc (t:ℝ) s, M.f θ r (M.eta36 θ t x n r) :=
    setIntegral_congr_fun measurableSet_Icc fun r hr =>
      drift_eq M θ t x n hM ⟨le_trans (NNReal.coe_nonneg t) hr.1, le_trans hr.2 h2⟩ ω
  rw [this, int_f_eta M θ t x n hM hx hε h1 h2]
  ring

lemma inAWith_eta (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hn : 0 < n)
    (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    M.InAWith S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) (fun _ _ => 0) := by
  have htT : (t:ℝ) ≤ M.T := by linarith [eps_nonneg M θ t x n hx]
  refine ⟨isAP_eta M θ t x n S hM hε, isAA_zero M t S, isStochInt_zero M t S,
    Filter.Eventually.of_forall fun ω => ⟨?_, ?_⟩⟩
  · refine (intOn_feta M θ t x n hM hε le_rfl le_rfl).congr_fun (fun r hr => ?_) measurableSet_Icc
    exact (drift_eq M θ t x n hM ⟨le_trans (NNReal.coe_nonneg t) hr.1, hr.2⟩ ω).symm
  · rw [fwd_eq M θ t x n hM hx hε (fun _ _ => (0:ℝ)) ω M.T (by exact_mod_cast htT) le_rfl rfl,
      min_eq_right (by simpa using hε), ← Lbar_eq_int M θ hM (NNReal.coe_nonneg t) htT]
    have := n_eps M θ t x n hn
    simp only [add_sub_cancel_left]
    linarith


lemma intOn_C₀_sub_eta (hM : M.A22) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t:ℝ) M.T) := by
  refine Measure.integrableOn_of_bounded (M := Real.sqrt (2 * M.Λ₀ * n)) (by simp)
    (measurable_const.sub (eta_measurable M θ t x n hM hε)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun r hr => ?_
  have h1 := eta_le M θ t x n hM hε hr.1 hr.2
  have h2 := eta_ge M θ t x n hM hε hr.1 hr.2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.sqrt_nonneg (2 * M.Λ₀ * n)]

lemma int_C₀_sub_eta_le (hM : M.A22) (hx : x ≤ M.Lbar θ t) (hε : (t:ℝ) + eps M θ t x n ≤ M.T) :
    ∫ s in Icc (t:ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤
      Real.sqrt (2 * M.Λ₀ * n) * eps M θ t x n := by
  set e := eps M θ t x n with he
  have he0 : 0 ≤ e := eps_nonneg M θ t x n hx
  have hU : Ico (t:ℝ) (t + e) ∪ Icc (t + e) M.T = Icc (t:ℝ) M.T :=
    Set.Ico_union_Icc_eq_Icc (by linarith) hε
  have hD : Disjoint (Ico (t:ℝ) (t + e)) (Icc (t + e) M.T) :=
    Set.disjoint_left.2 fun r h1 h2 => by linarith [h1.2, h2.1]
  have hI := intOn_C₀_sub_eta M θ t x n hM hε
  have hI1 : IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Ico (t:ℝ) (t + e)) :=
    hI.mono_set (fun r hr => ⟨hr.1, by have := (mem_Ico.1 hr).2; linarith⟩)
  have hI2 : IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t + e) M.T) :=
    hI.mono_set (fun r hr => ⟨by have := (mem_Icc.1 hr).1; linarith, (mem_Icc.1 hr).2⟩)
  rw [← hU, setIntegral_union hD measurableSet_Icc hI1 hI2]
  have e2 : ∫ s in Icc (t + e) M.T, (M.C₀ - M.eta36 θ t x n s) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0:ℝ)) fun r hr => by
      simp only; rw [eta_b2 M θ t x n hr.1 hr.2, sub_self]]
    simp
  have e1 : ∫ s in Ico (t:ℝ) (t + e), (M.C₀ - M.eta36 θ t x n s) ≤
      ∫ s in Ico (t:ℝ) (t + e), Real.sqrt (2 * M.Λ₀ * n) := by
    refine setIntegral_mono_on hI1 (integrableOn_const (by simp)) measurableSet_Ico
      fun r hr => ?_
    have := eta_ge M θ t x n hM hε hr.1 (by have := (mem_Ico.1 hr).2; linarith)
    linarith
  rw [setIntegral_const, Real.volume_real_Ico_of_le (by linarith), smul_eq_mul] at e1
  rw [e2, add_zero]
  linarith [e1]

lemma sqrt_bound {Λ a δ : ℝ} (hΛ : 0 < Λ) (ha : 0 ≤ a) (hδ : 0 < δ) {n : ℕ}
    (hn : 2 * Λ * a ^ 2 / δ ^ 2 ≤ n) (hn0 : 0 < n) :
    Real.sqrt (2 * Λ * n) * (a / n) ≤ δ := by
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hx0 : 0 ≤ Real.sqrt (2 * Λ * n) * (a / n) := by positivity
  have hsq : (Real.sqrt (2 * Λ * n) * (a / n)) ^ 2 ≤ δ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow]
    rw [div_le_iff₀ (by positivity)] at hn
    rw [show 2 * Λ * (n:ℝ) * (a ^ 2 / (n:ℝ) ^ 2) = 2 * Λ * a ^ 2 / n by field_simp]
    rw [div_le_iff₀ hnr]; linarith
  nlinarith

end Assembly

section Final
variable {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) {Ω : Type} [MeasurableSpace Ω]
  (S : Setting Ω) (θ : Θ) (t : ℝ≥0)

lemma choose_N (hM : M.A22) (ht : t < M.T) (δ : ℝ) (hδ : 0 < δ) (x : ℝ) (hx : x ≤ M.Lbar θ t)
    (L : ℝ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧ (t:ℝ) + eps M θ t x n ≤ M.T ∧
      Real.sqrt (2 * M.Λ₀ * n) * eps M θ t x n ≤ δ ∧ L ≤ n := by
  have hΛ := Λ₀_pos M hM
  have htT' : (t:ℝ) < M.T := by exact_mod_cast ht
  have htT : (0:ℝ) < (M.T:ℝ) - t := by linarith
  set a := M.Lbar θ t - x with ha
  have ha0 : 0 ≤ a := by linarith
  refine ⟨⌈a / ((M.T:ℝ) - t)⌉₊ + ⌈2 * M.Λ₀ * a ^ 2 / δ ^ 2⌉₊ + ⌈L⌉₊ + 1, fun n hn => ?_⟩
  have hn' : ((⌈a / ((M.T:ℝ) - t)⌉₊ + ⌈2 * M.Λ₀ * a ^ 2 / δ ^ 2⌉₊ + ⌈L⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast hn
  push_cast at hn'
  have c1 := Nat.le_ceil (a / ((M.T:ℝ) - t))
  have c2 := Nat.le_ceil (2 * M.Λ₀ * a ^ 2 / δ ^ 2)
  have c3 := Nat.le_ceil L
  have z1 : (0:ℝ) ≤ ⌈a / ((M.T:ℝ) - t)⌉₊ := Nat.cast_nonneg _
  have z2 : (0:ℝ) ≤ ⌈2 * M.Λ₀ * a ^ 2 / δ ^ 2⌉₊ := Nat.cast_nonneg _
  have z3 : (0:ℝ) ≤ ⌈L⌉₊ := Nat.cast_nonneg _
  have hn0 : 0 < n := by
    have : (0:ℝ) < n := by linarith
    exact_mod_cast this
  have hnr : (0:ℝ) < n := by exact_mod_cast hn0
  have hlt : a / n < (M.T : ℝ) - t := by
    rw [div_lt_iff₀ hnr]
    have : a / ((M.T:ℝ) - t) < n := by linarith
    rw [div_lt_iff₀ htT] at this
    linarith
  refine ⟨hn0, hlt, ?_, ?_, by linarith⟩
  · unfold eps; linarith
  · unfold eps; exact sqrt_bound hΛ ha0 hδ (by linarith) hn0

end Final


end L34
end DynPrincipalAgent.HJB

namespace DynPrincipalAgent.HJB
namespace L34

theorem part_ii_pos {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (hA : M.A31)
    (θ : Θ) (t : ℝ≥0) (x : ℝ) (n : ℕ) (hLx : M.Lund θ t < x) (hx : x ≤ M.Lbar θ t)
    (hε : (t:ℝ) + eps M θ t x n ≤ M.T) (hΛn : M.Λ₁ ≤ n) (s : ℝ≥0) (hts : t ≤ s) (hsT : s ≤ M.T)
    {Ω : Type} [MeasurableSpace Ω] (J : ℝ≥0 → Ω → ℝ) (ω : Ω) (hJ : J s ω = J t ω) :
    M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω := by
  have hΛ := Λ₀_pos M hM
  have h1 : (t:ℝ) ≤ s := by exact_mod_cast hts
  have h2 : (s:ℝ) ≤ M.T := by exact_mod_cast hsT
  have ht0 : (0:ℝ) ≤ t := NNReal.coe_nonneg t
  rw [fwd_eq M θ t x n hM hx hε J ω s hts hsT hJ]
  rcases lt_or_ge (s:ℝ) (t + eps M θ t x n) with hs | hs
  · rw [min_eq_left hs.le]
    have hneg : ∫ r in Icc (t:ℝ) s, M.f θ r M.C₀ ≤ 0 := by
      refine setIntegral_nonpos measurableSet_Icc fun r hr => ?_
      have := hM.f_le θ r ⟨le_trans ht0 hr.1, le_trans hr.2 h2⟩ M.C₀ le_rfl
      have : 0 < 1 / M.Λ₀ := by positivity
      have : -1 / M.Λ₀ = -(1 / M.Λ₀) := by ring
      linarith
    have hlip := hA.Lund_lip θ s ⟨le_trans ht0 h1, h2⟩ t ⟨ht0, le_trans h1 h2⟩
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (s:ℝ) - t)] at hlip
    have hl2 := (abs_le.1 hlip).2
    have : M.Λ₁ * ((s:ℝ) - t) ≤ n * ((s:ℝ) - t) :=
      mul_le_mul_of_nonneg_right hΛn (by linarith)
    linarith
  · rw [min_eq_right hs]
    have hsplit := Lbar_split M θ hM ht0 h1 h2
    have hne := n_eps M θ t x n (by
      rcases Nat.eq_zero_or_pos n with h | h
      · exfalso; subst h; simp at hΛn; linarith [hA.Λ₁_pos]
      · exact h)
    have hR := (hA.a27.R_bounds θ s ⟨le_trans ht0 h1, h2⟩).2
    have hc := hA.c_ge θ s ⟨le_trans ht0 h1, h2⟩
    have : 0 < 1 / M.Λ₀ := by positivity
    unfold Model.Lund
    have : (n:ℝ) * (t + eps M θ t x n - t) = n * eps M θ t x n := by ring
    linarith

theorem lemma34 {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (ht : t < M.T)
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ x : ℝ, x ≤ M.Lbar θ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ) ∧
    (M.A31 → ∀ x : ℝ, M.Lund θ t < x → x ≤ M.Lbar θ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ ∧
      ∀ J : ℝ≥0 → Ω → ℝ, M.IsStochInt S t (fun _ _ => 0) J →
        ∀ᵐ ω ∂S.P,
          (∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
            M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω) ∧
          M.hitTime θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J ω = M.T) := by
  have common : ∀ x : ℝ, x ≤ M.Lbar θ t → ∀ n : ℕ, 0 < n → (t:ℝ) + eps M θ t x n ≤ M.T →
      Real.sqrt (2 * M.Λ₀ * n) * eps M θ t x n ≤ δ →
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ := by
    intro x hx n hn hε hsq
    exact ⟨isAP_eta M θ t x n S hM hε, ⟨_, inAWith_eta M θ t x n S hM hx hn hε⟩,
      intOn_C₀_sub_eta M θ t x n hM hε,
      le_trans (int_C₀_sub_eta_le M θ t x n hM hx hε) hsq⟩
  refine ⟨fun x hx => ?_, fun hA x hLx hx => ?_⟩
  · obtain ⟨N, hN⟩ := choose_N M θ t hM ht δ hδ x hx 0
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4, -⟩ := hN n hn
    exact ⟨h1, h2, common x hx n h1 h3 h4⟩
  · obtain ⟨N, hN⟩ := choose_N M θ t hM ht δ hδ x hx M.Λ₁
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hN n hn
    obtain ⟨c1, c2, c3, c4⟩ := common x hx n h1 h3 h4
    refine ⟨h1, h2, c1, c2, c3, c4, fun J hJ => ?_⟩
    have hz := zero_J S t M.T J (by rw [← startAt_zero]; exact hJ.1) hJ.2
    filter_upwards [hz] with ω hω
    have key : ∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
        M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω :=
      fun s hts hsT => part_ii_pos M hM hA θ t x n hLx hx h3 h5 s hts hsT J ω (hω s hts hsT)
    refine ⟨key, ?_⟩
    unfold Model.hitTime hittingBtwn
    rw [if_neg]
    push_neg
    intro j hj
    have := key j hj.1 hj.2
    simp only [mem_Iic, not_le]
    linarith

end L34
end DynPrincipalAgent.HJB

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22)
    {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω) (θ : Θ) (t : ℝ≥0) (ht : t < M.T)
    (δ : ℝ) (hδ : 0 < δ) :
    (∀ x : ℝ, x ≤ M.Lbar θ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ) ∧
    (M.A31 → ∀ x : ℝ, M.Lund θ t < x → x ≤ M.Lbar θ t → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < n ∧ (M.Lbar θ t - x) / n < (M.T : ℝ) - t ∧
      M.IsAP S t (fun s _ => M.eta36 θ t x n s) ∧
      M.InA S θ t x (fun s _ => M.eta36 θ t x n s) (fun _ _ => 0) ∧
      IntegrableOn (fun s => M.C₀ - M.eta36 θ t x n s) (Icc (t : ℝ) M.T) ∧
      ∫ s in Icc (t : ℝ) M.T, (M.C₀ - M.eta36 θ t x n s) ≤ δ ∧
      ∀ J : ℝ≥0 → Ω → ℝ, M.IsStochInt S t (fun _ _ => 0) J →
        ∀ᵐ ω ∂S.P,
          (∀ s : ℝ≥0, t ≤ s → s ≤ M.T →
            M.Lund θ s < M.fwd θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J s ω) ∧
          M.hitTime θ t x (fun r _ => M.eta36 θ t x n r) (fun _ _ => 0) J ω = M.T) :=
  DynPrincipalAgent.HJB.L34.lemma34 M hM S θ t ht δ hδ
