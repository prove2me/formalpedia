-- Prove2me | Definitions.hex_32.hex_a3.Def_You2015_Asymp_Lib_DynC
-- name    : You2015_Asymp_Lib_DynC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:34:51.846899+00:00
-- url     : https://prove2.me/theorems/32a34471-5e40-502a-8121-d4ca54b23955
-- title:
--   Support library for You et al. (2015): Dynkin telescoping — mean-zero terms
-- statement:
--   The three mean-zero terms of the telescoping sum have zero expectation:
--   1. the mode-jump term $\chi_k\big(U(x_k,r(t_{k+1}),t_{k+1})-\sum_j(e^{\Delta\Gamma})_{r(t_k)j}U(x_k,j,t_{k+1})\big)$, by the Markov property;
--   2. the first-order martingale term $\chi_k\,U_x(\cdot)(M(t_{k+1}\wedge\sigma)-M(t_k\wedge\sigma))$, by optional stopping;
--   3. the second-order term $\chi_k\big(U_{xx}(\Delta M,\Delta M)-\text{covariation}\big)$, by the stopped covariance identity.
--
--   Used in the dyadic telescoping proof of the stopped Dynkin inequality behind Theorem 3.2 of You, Liu, Lu, Mao and Qiu (2015), for a hybrid SDE solution $x$ with Markov switching $r$, stopped at $\sigma\le T$ with $|x|\le R$ before $\sigma$, on the grid $t_k=kT/2^L$.
-- source:
--   S. You, Stabilization of Hybrid Systems by Feedback Control Based on Discrete-Time State Observations, PhD thesis, Univ. of Strathclyde, 2015, Ch. 4 (You, Liu, Lu, Mao, Qiu, SIAM J. Control Optim. 53(2) 2015), Section 3 (Theorems 3.1-3.2, Lemma 3.4, (3.15))

import Definitions.hex_8a.hex_5f.Def_You2015_Asymp_Lib_DynB
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
namespace You2015.Asymp.Lib
open You2015.Shared
theorem dynC_decomp {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ a, v a • EuclideanSpace.single a (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v]
  simp [EuclideanSpace.basisFun_apply]
theorem dynC_lin {n : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    A v = ∑ a, v a * A (EuclideanSpace.single a 1) := by
  conv_lhs => rw [dynC_decomp v]
  simp [map_sum, map_smul]
theorem dynC_bilin {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    B v v = ∑ a, ∑ b, v a * v b * B (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  rw [dynC_lin (B v) v]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := dynC_lin (B.flip (EuclideanSpace.single b 1)) v
  simp only [ContinuousLinearMap.flip_apply] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
theorem dynC_meas_pair {N : ℕ} {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (𝓕 : Filtration ℝ≥0 mΩ) (t : ℝ≥0) {X : Ω → E}
    (hX : Measurable[𝓕 t] X) {r : Ω → Fin N} (hr : Measurable[𝓕 t] r) (G : E → Fin N → ℝ)
    (hG : ∀ j, Continuous (fun y => G y j)) : Measurable[𝓕 t] (fun ω => G (X ω) (r ω)) := by
  have h : Measurable (fun p : E × Fin N => G p.1 p.2) :=
    measurable_from_prod_countable_left (fun j => (hG j).measurable)
  exact h.comp (hX.prodMk hr)
theorem dynC_int_sum_zero {P : Measure Ω} {ι : Type*} [Fintype ι] (F : ι → Ω → ℝ)
    (hi : ∀ i, Integrable (F i) P) (h0 : ∀ i, ∫ ω, F i ω ∂P = 0) :
    ∫ ω, ∑ i, F i ω ∂P = 0 := by
  rw [integral_finsetSum _ fun i _ => hi i]
  exact Finset.sum_eq_zero fun i _ => h0 i
theorem dynC_trunc {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (𝓕 : Filtration ℝ≥0 mΩ) (t : ℝ≥0) {X : Ω → E} (hX : Measurable[𝓕 t] X) (Rr : ℝ)
    {φ : Ω → ℝ} (hφ : Measurable[𝓕 t] φ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ω, ‖X ω‖ ≤ Rr → |φ ω| ≤ C) :
    StronglyMeasurable[𝓕 t] (fun ω => if ‖X ω‖ ≤ Rr then φ ω else 0) ∧
      ∀ ω, |(if ‖X ω‖ ≤ Rr then φ ω else 0)| ≤ C := by
  refine ⟨?_, fun ω => ?_⟩
  · have hs : MeasurableSet[𝓕 t] {ω | ‖X ω‖ ≤ Rr} :=
      (continuous_norm.measurable.comp hX) measurableSet_Iic
    exact (Measurable.ite hs hφ measurable_const).stronglyMeasurable
  · split_ifs with h
    · exact hb ω h
    · simpa using hC
theorem dynC_int_bdd {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F P) (C : ℝ) (hb : ∀ᵐ ω ∂P, |F ω| ≤ C) : Integrable F P :=
  Integrable.of_bound hF C (by filter_upwards [hb] with ω h; rwa [Real.norm_eq_abs])
theorem dynC_grid_le (T : ℝ≥0) (L k : ℕ) : grid T L k ≤ grid T L (k + 1) := by
  unfold grid; gcongr; exact_mod_cast Nat.le_succ k
theorem dynC_grid_succ (T : ℝ≥0) (L k : ℕ) : grid T L (k + 1) = grid T L k + T / 2 ^ L := by
  unfold grid; push_cast; ring
theorem dynC_single_norm {n : ℕ} (a : Fin n) : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
  simp
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {U Ut : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → ℝ}
  {Ux : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
  {Uxx : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 →
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)}
  {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)} {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
  {T R : ℝ≥0} {σ : Ω → ℝ≥0} {p q : ℝ≥0 → Ω → ℝ}
theorem dynC_chi_T (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) (ω : Ω)
    (h : dynChi σ T L k ω ≠ 0) : grid T L k ≤ T ∧ dynChi σ T L k ω = 1 := by
  unfold dynChi at h ⊢
  split_ifs at h ⊢ with h'
  · exact ⟨h'.le.trans (H.hσT ω), rfl⟩
  · exact absurd rfl h
theorem dynC_RX (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) :
    ∀ᵐ ω ∂P, ‖dynX x σ T L k ω‖ ≤ R := by
  filter_upwards [H.hR] with ω h
  exact h _ (min_le_right _ _)
theorem dynC_D_bound (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ L k, ∀ᵐ ω ∂P, ∀ a : Fin n,
      |(dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω) a| ≤ 2 * B := by
  obtain ⟨B, hB0, hB⟩ := dynB_martC_bound H
  refine ⟨B, hB0, fun L k => ?_⟩
  filter_upwards [hB] with ω hω a
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le _ a).trans ?_
  refine (norm_sub_le _ _).trans ?_
  have h1 := hω (min (grid T L (k + 1)) (σ ω)) (min_le_right _ _)
  have h2 := hω (min (grid T L k) (σ ω)) (min_le_right _ _)
  simp only [dynM]
  linarith
theorem dynC_D_sm (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) (a : Fin n) :
    StronglyMeasurable (fun ω =>
      (dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω) a) :=
  (PiLp.continuous_apply 2 _ a).comp_stronglyMeasurable
    (((dynB_sm_M H L (k + 1)).mono (S.𝓕.le _)).sub ((dynB_sm_M H L k).mono (S.𝓕.le _)))
theorem dynC_A1 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : ∫ ω, dynA1 S x U σ T L k ω ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  set tk := grid T L k with htk
  have hXm : Measurable[S.𝓕 tk] (dynX x σ T L k) := (dynB_sm_X H L k).measurable
  have hχm : Measurable[S.𝓕 tk] (dynChi σ T L k) := (dynB_sm_chi H L k).measurable
  set φ : Fin N → Ω → ℝ := fun j ω => dynChi σ T L k ω * U (dynX x σ T L k ω) j tk with hφ
  have hφm : ∀ j, Measurable[S.𝓕 tk] (φ j) := fun j => hχm.mul
    ((((H.hU.cont_U j).comp (continuous_id.prodMk continuous_const)).measurable).comp hXm)
  have hφb : ∀ j ω, ‖dynX x σ T L k ω‖ ≤ R → |φ j ω| ≤ C := by
    intro j ω hω
    by_cases h0 : dynChi σ T L k ω = 0
    · simp [hφ, h0, hC0]
    · obtain ⟨hT, h1⟩ := dynC_chi_T H L k ω h0
      simp only [hφ, h1, one_mul]
      exact (hC j _ tk hω hT).1
  have htr := fun j => dynC_trunc S.𝓕 tk hXm (R : ℝ) (hφm j) hC0 (hφb j)
  set Y : Fin N → Ω → ℝ := fun j ω => if ‖dynX x σ T L k ω‖ ≤ (R : ℝ) then φ j ω else 0 with hY
  set Ex : Fin N → Fin N → ℝ := fun i j => NormedSpace.exp (dynDt T L • Γ) i j with hEx
  set I : Fin N → Ω → ℝ := fun j ω => if S.r (grid T L (k + 1)) ω = j then 1 else 0 with hI
  have hrm : Measurable (S.r tk) := (S.markov.adapted tk).mono (S.𝓕.le tk) le_rfl
  have hEm : ∀ j, Measurable (fun ω => Ex (S.r tk ω) j) := fun j =>
    (measurable_of_countable (fun i => Ex i j)).comp hrm
  have hEb : ∀ j ω, |Ex (S.r tk ω) j| ≤ ∑ i, |Ex i j| := fun j ω =>
    Finset.single_le_sum (f := fun i => |Ex i j|) (fun i _ => abs_nonneg _) (Finset.mem_univ _)
  have hYsm : ∀ j, StronglyMeasurable (Y j) := fun j => (htr j).1.mono (S.𝓕.le tk)
  have hae : (fun ω => dynA1 S x U σ T L k ω) =ᵐ[P]
      fun ω => ∑ j, (Y j ω * I j ω - Y j ω * Ex (S.r tk ω) j) := by
    filter_upwards [dynC_RX H L k] with ω hω
    have e1 : ∀ i : Fin N, U (dynX x σ T L k ω) i tk
        = ∑ j, (if i = j then (1 : ℝ) else 0) * U (dynX x σ T L k ω) j tk := by
      intro i; simp
    simp only [dynA1, hY, hω, if_true, hφ, hI, hEx]
    rw [e1 (S.r (grid T L (k + 1)) ω), e1 (S.r tk ω), ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [integral_congr_ae hae]
  refine dynC_int_sum_zero _ (fun j => ?_) (fun j => ?_)
  · refine Integrable.sub ?_ ?_
    · refine dynC_int_bdd ((hYsm j).mul (jmp_ind_meas S _ j).stronglyMeasurable).aestronglyMeasurable
        C (Eventually.of_forall fun ω => ?_)
      rw [abs_mul]
      have h1 : |I j ω| ≤ 1 := by simp only [hI]; split_ifs <;> simp
      calc |Y j ω| * |I j ω| ≤ C * 1 := mul_le_mul ((htr j).2 ω) h1 (abs_nonneg _) hC0
        _ = C := mul_one C
    · refine dynC_int_bdd ((hYsm j).mul (hEm j).stronglyMeasurable).aestronglyMeasurable
        (C * ∑ i, |Ex i j|) (Eventually.of_forall fun ω => ?_)
      rw [abs_mul]
      exact mul_le_mul ((htr j).2 ω) (hEb j ω) (abs_nonneg _) hC0
  · have hi1 : Integrable (fun ω => Y j ω * I j ω) P := by
      refine dynC_int_bdd ((hYsm j).mul (jmp_ind_meas S _ j).stronglyMeasurable).aestronglyMeasurable
        C (Eventually.of_forall fun ω => ?_)
      rw [abs_mul]
      have h1 : |I j ω| ≤ 1 := by simp only [hI]; split_ifs <;> simp
      calc |Y j ω| * |I j ω| ≤ C * 1 := mul_le_mul ((htr j).2 ω) h1 (abs_nonneg _) hC0
        _ = C := mul_one C
    have hi2 : Integrable (fun ω => Y j ω * Ex (S.r tk ω) j) P := by
      refine dynC_int_bdd ((hYsm j).mul (hEm j).stronglyMeasurable).aestronglyMeasurable
        (C * ∑ i, |Ex i j|) (Eventually.of_forall fun ω => ?_)
      rw [abs_mul]
      exact mul_le_mul ((htr j).2 ω) (hEb j ω) (abs_nonneg _) hC0
    rw [integral_sub hi1 hi2]
    have hm := markov_mul S (s := tk) (T / 2 ^ L) (htr j).1 ⟨C, (htr j).2⟩ j
    rw [← dynC_grid_succ] at hm
    exact sub_eq_zero.2 hm
theorem dynC_A2 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : ∫ ω, dynA2 S f u τ x₀ x Ux σ T L k ω ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  obtain ⟨B, hB0, hB⟩ := dynC_D_bound H
  set tk := grid T L k with htk
  have hXm : Measurable[S.𝓕 tk] (dynX x σ T L k) := (dynB_sm_X H L k).measurable
  have hrm : Measurable[S.𝓕 tk] (S.r tk) := S.markov.adapted tk
  have hχm : Measurable[S.𝓕 tk] (dynChi σ T L k) := (dynB_sm_chi H L k).measurable
  set φ : Fin n → Ω → ℝ := fun a ω => dynChi σ T L k ω *
      Ux (dynX x σ T L k ω) (S.r tk ω) tk (EuclideanSpace.single a 1) with hφ
  have hφm : ∀ a, Measurable[S.𝓕 tk] (φ a) := fun a => hχm.mul
    (dynC_meas_pair S.𝓕 tk hXm hrm (fun y j => Ux y j tk (EuclideanSpace.single a 1))
      (fun j => ((H.hU.cont_Ux j).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const))
  have hφb : ∀ a ω, ‖dynX x σ T L k ω‖ ≤ R → |φ a ω| ≤ C := by
    intro a ω hω
    by_cases h0 : dynChi σ T L k ω = 0
    · simp [hφ, h0, hC0]
    · obtain ⟨hT, h1⟩ := dynC_chi_T H L k ω h0
      simp only [hφ, h1, one_mul]
      have hb := (hC (S.r tk ω) _ tk hω hT).2.2.1
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖Ux (dynX x σ T L k ω) (S.r tk ω) tk‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ C * 1 := by rw [dynC_single_norm]; gcongr
        _ = C := mul_one C
  have htr := fun a => dynC_trunc S.𝓕 tk hXm (R : ℝ) (hφm a) hC0 (hφb a)
  set Y : Fin n → Ω → ℝ := fun a ω => if ‖dynX x σ T L k ω‖ ≤ (R : ℝ) then φ a ω else 0 with hY
  set D : Ω → EuclideanSpace ℝ (Fin n) := fun ω =>
    dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω with hD
  have hae : (fun ω => dynA2 S f u τ x₀ x Ux σ T L k ω) =ᵐ[P]
      fun ω => ∑ a, Y a ω * D ω a := by
    filter_upwards [dynC_RX H L k] with ω hω
    simp only [dynA2, hY, hω, if_true, hφ]
    rw [dynC_lin _ (D ω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [integral_congr_ae hae]
  refine dynC_int_sum_zero _ (fun a => ?_) (fun a => ?_)
  · refine dynC_int_bdd (((htr a).1.mono (S.𝓕.le tk)).mul (dynC_D_sm H L k a)).aestronglyMeasurable
      (C * (2 * B)) ?_
    filter_upwards [hB L k] with ω hω
    rw [abs_mul]
    exact mul_le_mul ((htr a).2 ω) (hω a) (abs_nonneg _) hC0
  · exact martC_stopped_incr H.hx H.hσ (dynC_grid_le T L k) (htr a).1 ⟨C, (htr a).2⟩ a
theorem dynC_A3 (H : DynHyp S f u g K₁ K₂ K₃ U Ut Ux Uxx τ x₀ x J T R σ p q) (L k : ℕ) : ∫ ω, dynA3 S f u g τ x₀ x Uxx σ T L k ω ∂P = 0 := by
  obtain ⟨C, hC0, hC⟩ := dynB_cbound H
  obtain ⟨B, hB0, hB⟩ := dynC_D_bound H
  set tk := grid T L k with htk
  have hXm : Measurable[S.𝓕 tk] (dynX x σ T L k) := (dynB_sm_X H L k).measurable
  have hrm : Measurable[S.𝓕 tk] (S.r tk) := S.markov.adapted tk
  have hχm : Measurable[S.𝓕 tk] (dynChi σ T L k) := (dynB_sm_chi H L k).measurable
  set φ : Fin n → Fin n → Ω → ℝ := fun a b ω => dynChi σ T L k ω *
      Uxx (dynX x σ T L k ω) (S.r tk ω) tk (EuclideanSpace.single a 1)
        (EuclideanSpace.single b 1) with hφ
  have hφm : ∀ a b, Measurable[S.𝓕 tk] (φ a b) := fun a b => hχm.mul
    (dynC_meas_pair S.𝓕 tk hXm hrm
      (fun y j => Uxx y j tk (EuclideanSpace.single a 1) (EuclideanSpace.single b 1))
      (fun j => (((H.hU.cont_Uxx j).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).clm_apply continuous_const))
  have hφb : ∀ a b ω, ‖dynX x σ T L k ω‖ ≤ R → |φ a b ω| ≤ C := by
    intro a b ω hω
    by_cases h0 : dynChi σ T L k ω = 0
    · simp [hφ, h0, hC0]
    · obtain ⟨hT, h1⟩ := dynC_chi_T H L k ω h0
      simp only [hφ, h1, one_mul]
      have hb := (hC (S.r tk ω) _ tk hω hT).2.2.2
      rw [← Real.norm_eq_abs]
      calc _ ≤ ‖Uxx (dynX x σ T L k ω) (S.r tk ω) tk (EuclideanSpace.single a 1)‖
              * ‖EuclideanSpace.single b (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖Uxx (dynX x σ T L k ω) (S.r tk ω) tk‖ * ‖EuclideanSpace.single a (1 : ℝ)‖)
              * ‖EuclideanSpace.single b (1 : ℝ)‖ := by
            gcongr; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C * 1) * 1 := by rw [dynC_single_norm, dynC_single_norm]; gcongr
        _ = C := by ring
  have htr := fun a b => dynC_trunc S.𝓕 tk hXm (R : ℝ) (hφm a b) hC0 (hφb a b)
  set Y : Fin n → Fin n → Ω → ℝ := fun a b ω =>
    if ‖dynX x σ T L k ω‖ ≤ (R : ℝ) then φ a b ω else 0 with hY
  set D : Ω → EuclideanSpace ℝ (Fin n) := fun ω =>
    dynM S f u τ x₀ x σ T L (k + 1) ω - dynM S f u τ x₀ x σ T L k ω with hD
  set It : Fin n → Fin n → Ω → ℝ := fun a b ω => dynIto S g x σ T L k ω a b with hIt
  have hae : (fun ω => dynA3 S f u g τ x₀ x Uxx σ T L k ω) =ᵐ[P]
      fun ω => ∑ a, ∑ b, ((1 / 2) * (Y a b ω * (D ω a * D ω b))
        - (1 / 2) * (Y a b ω * It a b ω)) := by
    filter_upwards [dynC_RX H L k] with ω hω
    simp only [dynA3, hY, hω, if_true, hφ, hIt]
    rw [dynC_bilin _ (D ω), ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hi1 : ∀ a b, Integrable (fun ω => Y a b ω * (D ω a * D ω b)) P := fun a b => by
    refine dynC_int_bdd (((htr a b).1.mono (S.𝓕.le tk)).mul
      ((dynC_D_sm H L k a).mul (dynC_D_sm H L k b))).aestronglyMeasurable
      (C * ((2 * B) * (2 * B))) ?_
    filter_upwards [hB L k] with ω hω
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((htr a b).2 ω) (mul_le_mul (hω a) (hω b) (abs_nonneg _) (by positivity))
      (by positivity) hC0
  have hi2 : ∀ a b, Integrable (fun ω => Y a b ω * It a b ω) P := fun a b =>
    (dynB_Ito H L k a b).1.bdd_mul ((htr a b).1.mono (S.𝓕.le tk)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact (htr a b).2 ω)
  rw [integral_congr_ae hae]
  refine dynC_int_sum_zero _ (fun a => ?_) (fun a => ?_)
  · exact integrable_finset_sum _ fun b _ => ((hi1 a b).const_mul _).sub ((hi2 a b).const_mul _)
  · refine dynC_int_sum_zero _ (fun b => ((hi1 a b).const_mul _).sub ((hi2 a b).const_mul _))
      (fun b => ?_)
    rw [integral_sub ((hi1 a b).const_mul _) ((hi2 a b).const_mul _), integral_const_mul,
      integral_const_mul]
    have hc := martC_stopped_cov H.hx H.hσ (dynC_grid_le T L k) (htr a b).1 ⟨C, (htr a b).2⟩ a b
    simp only [hD, hIt, dynM, dynIto]
    rw [hc]
    ring
end You2015.Asymp.Lib


