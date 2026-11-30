-- Prove2me | Definitions.hex_d2.hex_f8.Def_DRSB_Lower
-- name    : DRSB_Lower
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:41.837845+00:00
-- url     : https://prove2.me/theorems/d2f8fa32-d899-5021-9499-49c2a863855b
-- title:
--   Lower bound for step contracts
-- statement:
--   For dyadic step payment rates, the contract $\xi=L_0+C-\kappa\int X+\sum_kz_k\Delta X_k+\frac12\sum_k\Gamma_k\Delta\langle X\rangle_k$ is admissible, has the step best response as optimal response, and gives the producer $-\exp(p(L_0-\delta TX_0+\int_0^T{\rm obj}))$.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_55.hex_2d.Def_DRSB_Brownian
import Definitions.hex_b4.hex_40.Def_DRSB_SICore
import Definitions.hex_4c.hex_a2.Def_DRSB_SILin
import Definitions.hex_e7.hex_61.Def_DRSB_QV
import Definitions.hex_94.hex_23.Def_DRSB_Pointwise
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DemandResponse.SecondBest
namespace DRX
variable {N d : ℕ}
noncomputable def low_τ (P : Params N d) (n k : ℕ) : ℝ := (k : ℝ) * P.T / 2 ^ n
theorem low_τ_nonneg (P : Params N d) (n k : ℕ) : 0 ≤ low_τ P n k := by
  unfold low_τ; have := P.hT; positivity
theorem low_τ_le (P : Params N d) (n k : ℕ) (hk : k ≤ 2 ^ n) : low_τ P n k ≤ P.T := by
  unfold low_τ
  have hT := P.hT
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_iff₀ h2]
  have : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  nlinarith
theorem low_τ_mono (P : Params N d) (n k : ℕ) : low_τ P n k ≤ low_τ P n (k + 1) := by
  unfold low_τ
  have hT := P.hT
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  apply div_le_div_of_nonneg_right _ h2.le
  push_cast; nlinarith
theorem low_τ_zero (P : Params N d) (n : ℕ) : low_τ P n 0 = 0 := by simp [low_τ]
theorem low_τ_last (P : Params N d) (n : ℕ) : low_τ P n (2 ^ n) = P.T := by
  unfold low_τ; push_cast; field_simp
theorem low_τ_succ_sub (P : Params N d) (n k : ℕ) :
    low_τ P n (k + 1) - low_τ P n k = P.T / 2 ^ n := by
  unfold low_τ; push_cast; ring
theorem low_cellIdx (P : Params N d) (n k : ℕ) (s : ℝ)
    (hs : s ∈ Set.Ioc (low_τ P n k) (low_τ P n (k + 1))) : cellIdx P.T n s = k := by
  unfold cellIdx
  have hT := P.hT
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ⌈s * 2 ^ n / P.T⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    obtain ⟨h1, h2'⟩ := hs
    unfold low_τ at h1 h2'
    constructor
    · simp only [Nat.add_sub_cancel]
      rw [lt_div_iff₀ hT]
      rw [div_lt_iff₀ h2] at h1
      linarith
    · rw [div_le_iff₀ hT]
      rw [le_div_iff₀ h2] at h2'
      push_cast at h2' ⊢; linarith
  rw [hc]; simp
theorem low_measurable_cellIdx (T : ℝ) (n : ℕ) : Measurable (cellIdx T n) := by
  unfold cellIdx
  have : Measurable (fun t : ℝ => t * 2 ^ n / T) := (measurable_id.mul_const _).div_const _
  exact (measurable_from_nat (f := fun m : ℕ => m - 1)).comp (Measurable.nat_ceil this)
theorem low_measurable_step {E : Type*} [MeasurableSpace E] (T : ℝ) (n : ℕ) (F : ℕ → E) :
    Measurable (fun s => F (cellIdx T n s)) :=
  measurable_from_nat.comp (low_measurable_cellIdx T n)
theorem low_cells (P : Params N d) (n : ℕ) (f : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hF : ∀ k < 2 ^ n, ∀ s ∈ Set.Ioc (low_τ P n k) (low_τ P n (k + 1)), f s = F k s)
    (hFi : ∀ k < 2 ^ n, IntervalIntegrable (F k) volume (low_τ P n k) (low_τ P n (k + 1))) :
    ∫ s in (0 : ℝ)..P.T, f s =
      ∑ k ∈ Finset.range (2 ^ n), ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), F k s := by
  have hcongr : ∀ k < 2 ^ n, ∀ᵐ s ∂volume,
      s ∈ Set.uIoc (low_τ P n k) (low_τ P n (k + 1)) → f s = F k s := by
    intro k hk
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le (low_τ_mono P n k)] at hs
    exact hF k hk s hs
  have hint : ∀ k < 2 ^ n, IntervalIntegrable f volume (low_τ P n k) (low_τ P n (k + 1)) := by
    intro k hk
    refine (hFi k hk).congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hcongr k hk] with s hs h using (hs h).symm
  have := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [low_τ_zero, low_τ_last] at this
  rw [← this]
  exact Finset.sum_congr rfl fun k hk => intervalIntegral.integral_congr_ae (hcongr k
      (Finset.mem_range.1 hk))
theorem low_sec {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E]
    [BorelSpace E] (P : Params N d) {f : Set.Icc (0 : ℝ) P.T → PathSpace P.T → E}
    (hf : IsStronglyProgressive (canonFilt P.T) f) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => f (clampT P s) ω) := by
  have h := (hf (termT P)).measurable
  have hm : @Measurable ℝ (Set.Iic (termT P) × PathSpace P.T) _
      (Subtype.instMeasurableSpace.prod (canonFilt P.T (termT P)))
      (fun s : ℝ => ((⟨clampT P s, (clampT P s).2.2⟩ : Set.Iic (termT P)), ω)) := by
    refine Measurable.prodMk ?_ measurable_const
    exact (continuous_projIcc.measurable).subtype_mk
  exact h.comp hm
theorem low_ii {g : ℝ → ℝ} (hg : Measurable g) (B : ℝ) (hb : ∀ s, |g s| ≤ B) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := B) (measure_Ioc_lt_top (μ := volume)).ne
    hg.aestronglyMeasurable (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]; exact hb s)
theorem low_meas_sum : Measurable (fun a : Fin N → ℝ => ∑ i, a i) := by
  fun_prop
theorem low_meas_c1 (P : Params N d) : Measurable (c1 P) := by
  unfold c1; fun_prop
theorem low_meas_c2 (P : Params N d) : Measurable (c2 P) := by
  unfold c2; fun_prop
theorem low_meas_sigmaSq (P : Params N d) : Measurable (sigmaSq P) := by
  unfold sigmaSq; fun_prop
theorem low_e_mem (P : Params N d) (a : Fin N → ℝ) (ha : a ∈ EffA P) :
    0 ≤ ∑ i, a i ∧ ∑ i, a i ≤ muBar P * P.Amax := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (ha i).1
  · unfold muBar; rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => (ha i).2
theorem low_u_mem (P : Params N d) (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    0 ≤ sigmaSq P b ∧ sigmaSq P b ≤ ∑ j, P.σ j ^ 2 := by
  unfold sigmaSq
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) ((P.hε.le).trans (hb j).1)
  · exact Finset.sum_le_sum fun j _ => by
      have := (hb j).2; have := sq_nonneg (P.σ j); nlinarith
theorem low_c1_mem (P : Params N d) (a : Fin N → ℝ) (ha : a ∈ EffA P) :
    0 ≤ c1 P a ∧ c1 P a ≤ (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 := by
  unfold c1
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      div_nonneg (sq_nonneg _) (P.hμ i).le)
  · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
    have hμ := P.hμ i
    rw [div_le_iff₀ hμ]
    have h1 := (ha i).1; have h2 := (ha i).2
    have : a i ^ 2 ≤ (P.μ i * P.Amax) ^ 2 := by nlinarith
    nlinarith
theorem low_c2_mem (P : Params N d) (b : Fin d → ℝ) (hb : b ∈ EffB P) :
    0 ≤ c2 P b ∧ c2 P b ≤ ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ := by
  unfold c2
  have key : ∀ j, 0 ≤ (b j)⁻¹ - 1 ∧ (b j)⁻¹ - 1 ≤ P.ε⁻¹ := by
    intro j
    have h1 := (hb j).1; have h2 := (hb j).2; have hε := P.hε
    have hbpos : 0 < b j := lt_of_lt_of_le hε h1
    constructor
    · rw [sub_nonneg]; exact one_le_inv_iff₀.2 ⟨hbpos, h2⟩
    · have : (b j)⁻¹ ≤ P.ε⁻¹ := inv_anti₀ hε h1
      linarith
  have hc : ∀ j, 0 ≤ P.σ j ^ 2 / P.lam j := fun j => div_nonneg (sq_nonneg _) (P.hlam j).le
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (key j).1
  · exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j).2 (hc j)
theorem low_path (P : Params N d) (ν : Control P) (t : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) :
    ω t = P.X0 + driftCompensated P ν t ω - ∫ s in (0 : ℝ)..(t : ℝ), ∑ i, ν.α (clampT P s) ω i := by
  unfold driftCompensated; ring
theorem low_clampT_coe (P : Params N d) (s : ℝ) (hs : s ∈ Set.Icc 0 P.T) :
    (clampT P s : ℝ) = s := by
  unfold clampT; rw [Set.projIcc_of_mem _ hs]
theorem low_grid_coe (P : Params N d) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    (clampT P (low_τ P n k) : ℝ) = low_τ P n k :=
  low_clampT_coe P _ ⟨low_τ_nonneg P n k, low_τ_le P n k hk⟩
theorem low_e_meas (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => ∑ i, ν.α (clampT P s) ω i) :=
  low_meas_sum.comp (low_sec P ν.α_prog ω)
theorem low_u_meas (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => sigmaSq P (ν.β (clampT P s) ω)) :=
  (low_meas_sigmaSq P).comp (low_sec P ν.β_prog ω)
theorem low_c1_meas (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => c1 P (ν.α (clampT P s) ω)) :=
  (low_meas_c1 P).comp (low_sec P ν.α_prog ω)
theorem low_c2_meas (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    Measurable (fun s : ℝ => c2 P (ν.β (clampT P s) ω)) :=
  (low_meas_c2 P).comp (low_sec P ν.β_prog ω)
theorem low_e_abs (P : Params N d) (ν : Control P) (s : ℝ) (ω : PathSpace P.T) :
    |∑ i, ν.α (clampT P s) ω i| ≤ muBar P * P.Amax := by
  have h := low_e_mem P _ (ν.α_mem (clampT P s) ω)
  rw [abs_of_nonneg h.1]; exact h.2
theorem low_u_abs (P : Params N d) (ν : Control P) (s : ℝ) (ω : PathSpace P.T) :
    |sigmaSq P (ν.β (clampT P s) ω)| ≤ ∑ j, P.σ j ^ 2 := by
  have h := low_u_mem P _ (ν.β_mem (clampT P s) ω)
  rw [abs_of_nonneg h.1]; exact h.2
theorem low_c1_abs (P : Params N d) (ν : Control P) (s : ℝ) (ω : PathSpace P.T) :
    |c1 P (ν.α (clampT P s) ω)| ≤ (1 / 2) * ∑ i, P.μ i * P.Amax ^ 2 := by
  have h := low_c1_mem P _ (ν.α_mem (clampT P s) ω)
  rw [abs_of_nonneg h.1]; exact h.2
theorem low_c2_abs (P : Params N d) (ν : Control P) (s : ℝ) (ω : PathSpace P.T) :
    |c2 P (ν.β (clampT P s) ω)| ≤ ∑ j, P.σ j ^ 2 / P.lam j * P.ε⁻¹ := by
  have h := low_c2_mem P _ (ν.β_mem (clampT P s) ω)
  rw [abs_of_nonneg h.1]; exact h.2
theorem low_e_ii (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ∑ i, ν.α (clampT P s) ω i) volume a b :=
  low_ii (low_e_meas P ν ω) _ (fun s => low_e_abs P ν s ω) a b
theorem low_u_ii (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => sigmaSq P (ν.β (clampT P s) ω)) volume a b :=
  low_ii (low_u_meas P ν ω) _ (fun s => low_u_abs P ν s ω) a b
theorem low_c1_ii (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => c1 P (ν.α (clampT P s) ω)) volume a b :=
  low_ii (low_c1_meas P ν ω) _ (fun s => low_c1_abs P ν s ω) a b
theorem low_c2_ii (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => c2 P (ν.β (clampT P s) ω)) volume a b :=
  low_ii (low_c2_meas P ν ω) _ (fun s => low_c2_abs P ν s ω) a b
theorem low_path_cont (P : Params N d) (ω : PathSpace P.T) :
    Continuous (fun s : ℝ => ω (clampT P s)) :=
  ω.continuous.comp (continuous_projIcc (h := P.hT.le))
theorem low_path_ii (P : Params N d) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ω (clampT P s)) volume a b :=
  (low_path_cont P ω).intervalIntegrable a b
theorem low_md_M (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) : (mdOf P ν Q h).M = driftCompensated P ν := rfl
theorem low_md_pr (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (s : ℝ) : (mdOf P ν Q h).pr s = clampT P s := rfl
theorem low_md_grid (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n k : ℕ) :
    (mdOf P ν Q h).grid n k = clampT P (low_τ P n k) := rfl
theorem low_md_a (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (t : Set.Icc (0 : ℝ) P.T) (ω : PathSpace P.T) :
    (mdOf P ν Q h).a t ω = sigmaSq P (ν.β t ω) := rfl
theorem low_md_t0 (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) : (mdOf P ν Q h).t0 = initT P := rfl
theorem low_md_tT (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) : (mdOf P ν Q h).tT = termT P := rfl
theorem low_md_S (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) : (mdOf P ν Q h).S = ∑ j, P.σ j ^ 2 := rfl
theorem low_M_cont (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (ω : PathSpace P.T) :
    Continuous (fun s : ℝ => driftCompensated P ν (clampT P s) ω) :=
  ((mdOf P ν Q h).cont ω).comp (continuous_projIcc (h := P.hT.le))
noncomputable def low_IX (P : Params N d) (ω : PathSpace P.T) : ℝ :=
  ∫ s in (0 : ℝ)..P.T, ω (clampT P s)
noncomputable def low_K (P : Params N d) (ν : Control P) (ω : PathSpace P.T) : ℝ :=
  ∫ s in (0 : ℝ)..P.T, ∫ r in (0 : ℝ)..s, ∑ i, ν.α (clampT P r) ω i
theorem low_IX_eq (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (ω : PathSpace P.T) :
    low_IX P ω = P.T * P.X0
      + (∫ s in (0 : ℝ)..P.T, (driftCompensated P ν (clampT P s) ω
          - driftCompensated P ν (initT P) ω))
      + P.T * driftCompensated P ν (initT P) ω - low_K P ν ω := by
  unfold low_IX low_K
  set M0 := driftCompensated P ν (initT P) ω
  have hT := P.hT
  have hpt : Set.EqOn (fun s : ℝ => ω (clampT P s))
      (fun s => (P.X0 + M0) + ((driftCompensated P ν (clampT P s) ω - M0)
        - ∫ r in (0 : ℝ)..s, ∑ i, ν.α (clampT P r) ω i)) (Set.uIcc 0 P.T) := by
    intro s hs
    rw [Set.uIcc_of_le hT.le] at hs
    simp only
    rw [low_path P ν (clampT P s) ω, low_clampT_coe P s hs]
    ring
  rw [intervalIntegral.integral_congr hpt]
  have hF : Continuous (fun s : ℝ => ∫ r in (0 : ℝ)..s, ∑ i, ν.α (clampT P r) ω i) :=
    intervalIntegral.continuous_primitive (fun a b => low_e_ii P ν ω a b) 0
  have hM := low_M_cont P ν Q h ω
  have h1 : IntervalIntegrable (fun s : ℝ => driftCompensated P ν (clampT P s) ω - M0
      - ∫ r in (0 : ℝ)..s, ∑ i, ν.α (clampT P r) ω i) volume 0 P.T :=
    ((hM.sub continuous_const).sub hF).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun s : ℝ => driftCompensated P ν (clampT P s) ω - M0)
      volume 0 P.T := (hM.sub continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const h1,
    intervalIntegral.integral_sub h2 (hF.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  ring
noncomputable def low_SZ (P : Params N d) (n : ℕ) (z : ℕ → ℝ) (ω : PathSpace P.T) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n),
    z k * (ω (clampT P (low_τ P n (k + 1))) - ω (clampT P (low_τ P n k)))
theorem low_SZ_eq (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (ω : PathSpace P.T) :
    low_SZ P n z ω = (mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).tT ω
      - ∑ k ∈ Finset.range (2 ^ n), z k *
          ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, ν.α (clampT P s) ω i := by
  unfold low_SZ DRS.MD.elemInt
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have hle : ∀ j, (mdOf P ν Q h).grid n j ≤ (mdOf P ν Q h).tT := fun j =>
    ((mdOf P ν Q h).grid n j).2.2
  rw [min_eq_left (hle _), min_eq_left (hle _), low_md_M, low_md_grid, low_md_grid,
    low_path P ν (clampT P (low_τ P n (k + 1))) ω, low_path P ν (clampT P (low_τ P n k)) ω,
    low_grid_coe P n (k + 1) hk', low_grid_coe P n k hk'.le,
    ← intervalIntegral.integral_interval_sub_left (low_e_ii P ν ω 0 (low_τ P n (k + 1)))
      (low_e_ii P ν ω 0 (low_τ P n k))]
  ring
noncomputable def low_dq (P : Params N d) (s t : ℝ) (m : ℕ) (ω : PathSpace P.T) : ℝ :=
  ∑ i ∈ Finset.range (2 ^ m),
    (ω (clampT P (s + (i + 1) * (t - s) / 2 ^ m)) - ω (clampT P (s + i * (t - s) / 2 ^ m))) ^ 2
noncomputable def low_PQ (P : Params N d) (s t : ℝ) (ω : PathSpace P.T) : ℝ :=
  limsup (fun m => low_dq P s t m ω) atTop
theorem low_PQ_ae (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n k : ℕ) (hk : k < 2 ^ n) :
    ∀ᵐ ω ∂Q, low_PQ P (low_τ P n k) (low_τ P n (k + 1)) ω =
      ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω) := by
  have := h.1
  have := (mdOf P ν Q h).dyQV_tendsto (fun t ω => ω t) (fun s ω => ∑ i, ν.α (clampT P s) ω i)
    (muBar P * P.Amax) (fun s ω => low_e_abs P ν s ω) (fun ω => low_e_meas P ν ω)
    (fun _ => P.X0) (fun t ω => low_path P ν t ω) (low_τ P n k) (low_τ P n (k + 1))
    (low_τ_nonneg P n k) (low_τ_mono P n k) (low_τ_le P n (k + 1) hk)
  filter_upwards [this] with ω hω
  unfold low_PQ
  have e : (fun m => low_dq P (low_τ P n k) (low_τ P n (k + 1)) m ω) =
      fun m => (mdOf P ν Q h).dyQV (fun t ω => ω t) (low_τ P n k) (low_τ P n (k + 1)) m ω := rfl
  rw [e, hω.limsup_eq]
  unfold DRS.MD.A
  change (∫ s in (0 : ℝ)..low_τ P n (k + 1), sigmaSq P (ν.β (clampT P s) ω))
    - (∫ s in (0 : ℝ)..low_τ P n k, sigmaSq P (ν.β (clampT P s) ω)) = _
  rw [intervalIntegral.integral_interval_sub_left (low_u_ii P ν ω _ _) (low_u_ii P ν ω _ _)]
theorem low_τ_mono' (P : Params N d) (n : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    low_τ P n j ≤ low_τ P n k := by
  unfold low_τ
  have hT := P.hT
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  nlinarith
theorem low_simpleEval_cell (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n k : ℕ) (hk : k < 2 ^ n) (ξ : ℕ → PathSpace P.T → ℝ) (s : ℝ)
    (hs : s ∈ Set.Ioc (low_τ P n k) (low_τ P n (k + 1))) (ω : PathSpace P.T) :
    (mdOf P ν Q h).simpleEval n ξ ((mdOf P ν Q h).pr s) ω = ξ k ω := by
  have hs0 : s ∈ Set.Icc 0 P.T :=
    ⟨(low_τ_nonneg P n k).trans hs.1.le, hs.2.trans (low_τ_le P n (k + 1) hk)⟩
  have hprs : ((mdOf P ν Q h).pr s : ℝ) = s := low_clampT_coe P s hs0
  have hcond : ∀ j, j < 2 ^ n → (((mdOf P ν Q h).grid n j < (mdOf P ν Q h).pr s ∧
      (mdOf P ν Q h).pr s ≤ (mdOf P ν Q h).grid n (j + 1)) ↔
        (low_τ P n j < s ∧ s ≤ low_τ P n (j + 1))) := by
    intro j hj
    rw [← Subtype.coe_lt_coe, ← Subtype.coe_le_coe, hprs, low_md_grid, low_md_grid,
      low_grid_coe P n j hj.le, low_grid_coe P n (j + 1) hj]
  unfold DRS.MD.simpleEval
  rw [Finset.sum_eq_single k]
  · rw [if_pos ((hcond k hk).2 hs)]
  · intro j hj hjk
    rw [if_neg]
    rw [hcond j (Finset.mem_range.1 hj)]
    rintro ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have := low_τ_mono' P n (show j + 1 ≤ k by omega); linarith [hs.1]
    · have := low_τ_mono' P n (show k + 1 ≤ j by omega); linarith [hs.2]
  · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
theorem low_prog_det (P : Params N d) (g : Set.Icc (0 : ℝ) P.T → ℝ) (hg : Measurable g) :
    IsStronglyProgressive (canonFilt P.T) (fun s (_ : PathSpace P.T) => g s) := fun _ =>
  (hg.comp (measurable_subtype_coe.comp measurable_fst)).stronglyMeasurable
theorem low_simpleEval_meas (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (ω : PathSpace P.T) :
    Measurable (fun s => (mdOf P ν Q h).simpleEval n (fun k _ => z k) s ω) := by
  unfold DRS.MD.simpleEval
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ measurable_const measurable_const
  have : {s : Set.Icc (0 : ℝ) P.T | (mdOf P ν Q h).grid n k < s ∧
      s ≤ (mdOf P ν Q h).grid n (k + 1)} = Subtype.val ⁻¹'
        Set.Ioc ((mdOf P ν Q h).grid n k : ℝ) ((mdOf P ν Q h).grid n (k + 1) : ℝ) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ioc, Subtype.coe_lt_coe,
      Subtype.coe_le_coe]
  rw [this]; exact measurable_subtype_coe measurableSet_Ioc
theorem low_simpleEval_abs (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (s : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) :
    |(mdOf P ν Q h).simpleEval n (fun k _ => z k) s ω| ≤ ∑ k ∈ Finset.range (2 ^ n), |z k| := by
  unfold DRS.MD.simpleEval
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  split_ifs <;> simp
noncomputable def low_phi (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (c : ℝ) :
    Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ :=
  fun s ω => (mdOf P ν Q h).simpleEval n (fun k _ => z k) s ω + c * (P.T - (s : ℝ))
theorem low_phi_prog (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (c : ℝ) :
    IsStronglyProgressive (canonFilt P.T) (low_phi P ν Q h n z c) :=
  low_prog_det P (fun s => (mdOf P ν Q h).simpleEval n (fun k _ => z k) s 0
      + c * (P.T - (s : ℝ)))
    ((low_simpleEval_meas P ν Q h n z 0).add
      (measurable_const.mul (measurable_const.sub measurable_subtype_coe)))
theorem low_phi_abs (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (c : ℝ) (s : Set.Icc (0 : ℝ) P.T)
    (ω : PathSpace P.T) :
    |low_phi P ν Q h n z c s ω| ≤ ∑ k ∈ Finset.range (2 ^ n), |z k| + |c| * P.T := by
  unfold low_phi
  refine (abs_add_le _ _).trans (add_le_add (low_simpleEval_abs P ν Q h n z s ω) ?_)
  rw [abs_mul]
  have h1 := s.2.1; have h2 := s.2.2
  have : |P.T - (s : ℝ)| ≤ P.T := by rw [abs_le]; constructor <;> linarith
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
theorem low_elemInt_t0 (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (ξ : ℕ → PathSpace P.T → ℝ) (ω : PathSpace P.T) :
    (mdOf P ν Q h).elemInt n ξ (mdOf P ν Q h).t0 ω = 0 := by
  unfold DRS.MD.elemInt
  refine Finset.sum_eq_zero fun k _ => ?_
  have hle : ∀ j, (mdOf P ν Q h).t0 ≤ (mdOf P ν Q h).grid n j := fun j =>
    ((mdOf P ν Q h).grid n j).2.1
  rw [min_eq_right (hle _), min_eq_right (hle _)]; ring
theorem low_SI (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (c : ℝ) :
    ∃ J : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ,
      (mdOf P ν Q h).IsSI (low_phi P ν Q h n z c)
        (fun t ω => (mdOf P ν Q h).elemInt n (fun k _ => z k) t ω + c * J t ω) ∧
      (J (mdOf P ν Q h).tT =ᵐ[Q] fun ω => ∫ s in (0 : ℝ)..P.T,
        ((mdOf P ν Q h).M ((mdOf P ν Q h).pr s) ω - (mdOf P ν Q h).M (mdOf P ν Q h).t0 ω)) ∧
      J (mdOf P ν Q h).t0 =ᵐ[Q] 0 := by
  have := h.1
  obtain ⟨J, hJ, hJT⟩ := (mdOf P ν Q h).SI_tau
  exact ⟨J, (mdOf P ν Q h).SI_add ((mdOf P ν Q h).SI_step n z)
    ((mdOf P ν Q h).SI_smul c hJ)
    ((mdOf P ν Q h).measurable_pr_det (g := fun x => c * (P.T - x)) (by fun_prop)),
    hJT, (mdOf P ν Q h).SI_zero hJ⟩
theorem low_qv_cells (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) (c : ℝ) (ω : PathSpace P.T) :
    (mdOf P ν Q h).qv (low_phi P ν Q h n z c) 0 P.T ω =
      ∑ k ∈ Finset.range (2 ^ n), ∫ s in (low_τ P n k)..(low_τ P n (k + 1)),
        (z k + c * (P.T - s)) ^ 2 * sigmaSq P (ν.β (clampT P s) ω) := by
  unfold DRS.MD.qv
  refine low_cells P n _ _ (fun k hk s hs => ?_) (fun k hk => ?_)
  · have hs0 : s ∈ Set.Icc 0 P.T :=
      ⟨(low_τ_nonneg P n k).trans hs.1.le, hs.2.trans (low_τ_le P n (k + 1) hk)⟩
    simp only [low_phi]
    rw [low_simpleEval_cell P ν Q h n k hk _ s hs ω, low_md_pr, low_clampT_coe P s hs0]
    rfl
  · exact (low_u_ii P ν ω _ _).continuousOn_mul (by fun_prop)
noncomputable def low_Gmin (P : Params N d) (z g : ℝ) : ℝ :=
  z * ∑ i, ahat P z i + c1 P (ahat P z) + (1 / 2) * (c2 P (bhat P g) - g * sigmaSq P (bhat P g))
noncomputable def low_C (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 ^ n), P.T / 2 ^ n * low_Gmin P (z k) (g k)
noncomputable def low_xi (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (ω : PathSpace P.T) : ℝ :=
  L0 P + low_C P n z g - P.κ * low_IX P ω + low_SZ P n z ω
    + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n),
        (g k + P.r * z k ^ 2) * low_PQ P (low_τ P n k) (low_τ P n (k + 1)) ω
theorem low_xi_ae (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z g : ℕ → ℝ) :
    ∀ᵐ ω ∂Q, low_xi P n z g ω = L0 P + low_C P n z g - P.κ * low_IX P ω
      + (mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).tT ω
      - ∑ k ∈ Finset.range (2 ^ n), z k *
          (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, ν.α (clampT P s) ω i)
      + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
          ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω) := by
  have hall : ∀ᵐ ω ∂Q, ∀ k ∈ Finset.range (2 ^ n),
      low_PQ P (low_τ P n k) (low_τ P n (k + 1)) ω =
        ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω) :=
    (Filter.eventually_all_finset _).2 fun k hk =>
      low_PQ_ae P ν Q h n k (Finset.mem_range.1 hk)
  filter_upwards [hall] with ω hω
  unfold low_xi
  have hs : ∑ k ∈ Finset.range (2 ^ n),
        (g k + P.r * z k ^ 2) * low_PQ P (low_τ P n k) (low_τ P n (k + 1)) ω
      = ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
          ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω) :=
    Finset.sum_congr rfl fun k hk => by rw [hω k hk]
  rw [low_SZ_eq P ν Q h n z ω, hs]
  ring
noncomputable def low_G (P : Params N d) (ν : Control P) (zk gk : ℝ) (s : ℝ)
    (ω : PathSpace P.T) : ℝ :=
  zk * ∑ i, ν.α (clampT P s) ω i + c1 P (ν.α (clampT P s) ω)
    + (1 / 2) * c2 P (ν.β (clampT P s) ω) - (1 / 2) * gk * sigmaSq P (ν.β (clampT P s) ω)
theorem low_G_ii (P : Params N d) (ν : Control P) (zk gk : ℝ) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s => low_G P ν zk gk s ω) volume a b := by
  unfold low_G
  exact ((((low_e_ii P ν ω a b).const_mul zk).add (low_c1_ii P ν ω a b)).add
    ((low_c2_ii P ν ω a b).const_mul _)).sub ((low_u_ii P ν ω a b).const_mul _)
theorem low_G_ge (P : Params N d) (ν : Control P) (zk gk : ℝ) (s : ℝ) (ω : PathSpace P.T) :
    low_Gmin P zk gk ≤ low_G P ν zk gk s ω := by
  have h1 := ((prop2_1_best_response P).1 zk).2 _ (ν.α_mem (clampT P s) ω)
  have h2 := ((prop2_1_best_response P).2.1 gk).2 _ (ν.β_mem (clampT P s) ω)
  unfold low_Gmin low_G
  nlinarith
theorem low_cost_ii (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (a b : ℝ) :
    IntervalIntegrable (fun s => costRate P ν (clampT P s) ω) volume a b := by
  unfold costRate
  exact (low_c1_ii P ν ω a b).add ((low_c2_ii P ν ω a b).const_mul _)
theorem low_cell_id (P : Params N d) (ν : Control P) (ω : PathSpace P.T) (zk gk a b : ℝ) :
    -(zk * ∫ s in a..b, ∑ i, ν.α (clampT P s) ω i)
      + (1 / 2) * ((gk + P.r * zk ^ 2) * ∫ s in a..b, sigmaSq P (ν.β (clampT P s) ω))
      - ∫ s in a..b, costRate P ν (clampT P s) ω
      = -(∫ s in a..b, low_G P ν zk gk s ω)
        + P.r / 2 * ∫ s in a..b, (zk + 0 * (P.T - s)) ^ 2
            * sigmaSq P (ν.β (clampT P s) ω) := by
  have he := low_e_ii P ν ω a b
  have hu := low_u_ii P ν ω a b
  have h1 := low_c1_ii P ν ω a b
  have h2 := low_c2_ii P ν ω a b
  have hq : (fun s : ℝ => (zk + 0 * (P.T - s)) ^ 2
      * sigmaSq P (ν.β (clampT P s) ω)) = fun s => zk ^ 2 * sigmaSq P (ν.β (clampT P s) ω) := by
    ext s; ring
  rw [hq, intervalIntegral.integral_const_mul]
  unfold low_G costRate
  rw [intervalIntegral.integral_sub (((he.const_mul zk).add h1).add (h2.const_mul _))
      (hu.const_mul _),
    intervalIntegral.integral_add ((he.const_mul zk).add h1) (h2.const_mul _),
    intervalIntegral.integral_add (he.const_mul zk) h1,
    intervalIntegral.integral_add h1 (h2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring
theorem low_eL0 (P : Params N d) : Real.exp (-P.r * L0 P) = -P.R0 := by
  unfold L0
  have hr := P.hr; have hR := P.hR0
  rw [show -P.r * (-(1 / P.r) * Real.log (-P.R0)) = Real.log (-P.R0) by field_simp]
  exact Real.exp_log (by linarith)
theorem low_cons_repr (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z g : ℕ → ℝ)
    (J : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ) :
    ∀ᵐ ω ∂Q, -P.r * (low_xi P n z g ω + ∫ s in (0 : ℝ)..P.T,
        (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω))
      = -P.r * L0 P + ((-P.r) * (((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).tT ω
            + 0 * J (mdOf P ν Q h).tT ω)
          - ((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).t0 ω
            + 0 * J (mdOf P ν Q h).t0 ω))
          - (-P.r) ^ 2 / 2 * (mdOf P ν Q h).qv (low_phi P ν Q h n z 0)
              ((mdOf P ν Q h).t0 : ℝ) ((mdOf P ν Q h).tT : ℝ) ω)
        + P.r * ((∑ k ∈ Finset.range (2 ^ n),
            ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), low_G P ν (z k) (g k) s ω)
          - low_C P n z g) := by
  filter_upwards [low_xi_ae P ν Q h n z g] with ω hω
  rw [hω]
  have hq : (mdOf P ν Q h).qv (low_phi P ν Q h n z 0)
      ((mdOf P ν Q h).t0 : ℝ) ((mdOf P ν Q h).tT : ℝ) ω = _ := low_qv_cells P ν Q h n z 0 ω
  rw [hq, low_elemInt_t0, intervalIntegral.integral_sub ((low_path_ii P ω 0 P.T).const_mul P.κ)
    (low_cost_ii P ν ω 0 P.T), intervalIntegral.integral_const_mul,
    low_cells P n (fun s => costRate P ν (clampT P s) ω) (fun _ s => costRate P ν (clampT P s) ω)
      (fun _ _ _ _ => rfl) (fun _ _ => low_cost_ii P ν ω _ _)]
  have hsum := Finset.sum_congr (rfl : Finset.range (2 ^ n) = _)
    (fun k _ => low_cell_id P ν ω (z k) (g k) (low_τ P n k) (low_τ P n (k + 1)))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum] at hsum
  unfold low_IX
  linear_combination (-P.r) * hsum
theorem low_sumG_ge (P : Params N d) (ν : Control P) (n : ℕ) (z g : ℕ → ℝ)
    (ω : PathSpace P.T) :
    low_C P n z g ≤ ∑ k ∈ Finset.range (2 ^ n),
      ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), low_G P ν (z k) (g k) s ω := by
  unfold low_C
  refine Finset.sum_le_sum fun k _ => ?_
  have : P.T / 2 ^ n * low_Gmin P (z k) (g k) =
      ∫ _ in (low_τ P n k)..(low_τ P n (k + 1)), low_Gmin P (z k) (g k) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, low_τ_succ_sub]
  rw [this]
  exact intervalIntegral.integral_mono_on (low_τ_mono P n k) intervalIntegrable_const
    (low_G_ii P ν _ _ ω _ _) (fun s _ => low_G_ge P ν _ _ s ω)
theorem low_cons_cei (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z : ℕ → ℝ) :
    ∃ J : Set.Icc (0 : ℝ) P.T → PathSpace P.T → ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((-P.r) * (((mdOf P ν Q h).elemInt n (fun k _ => z k)
            (mdOf P ν Q h).tT ω + 0 * J (mdOf P ν Q h).tT ω)
          - ((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).t0 ω
            + 0 * J (mdOf P ν Q h).t0 ω))
          - (-P.r) ^ 2 / 2 * (mdOf P ν Q h).qv (low_phi P ν Q h n z 0)
              ((mdOf P ν Q h).t0 : ℝ) ((mdOf P ν Q h).tT : ℝ) ω)) ∂Q = 1 := by
  have := h.1
  obtain ⟨J, hI, -, -⟩ := low_SI P ν Q h n z 0
  refine ⟨J, ?_⟩
  have hcei := (mdOf P ν Q h).SI_cei (low_phi_prog P ν Q h n z 0) _
    (low_phi_abs P ν Q h n z 0) hI (mdOf P ν Q h).t0 (mdOf P ν Q h).tT
    (show (0 : ℝ) ≤ P.T from P.hT.le) (-P.r) Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at hcei
  exact hcei
theorem low_cons_ge (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z g : ℕ → ℝ) :
    ENNReal.ofReal (-P.R0) ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (-P.r * (low_xi P n z g ω +
      (∫ s in (0 : ℝ)..P.T, (P.κ * ω (clampT P s) - costRate P ν (clampT P s) ω))))) ∂Q := by
  obtain ⟨J, hJ⟩ := low_cons_cei P ν Q h n z
  rw [← mul_one (ENNReal.ofReal (-P.R0)), ← hJ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [low_cons_repr P ν Q h n z g J] with ω hω
  rw [hω, ← ENNReal.ofReal_mul (by linarith [P.hR0])]
  apply ENNReal.ofReal_le_ofReal
  rw [← low_eL0, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have := low_sumG_ge P ν n z g ω
  have hr := P.hr
  nlinarith
noncomputable def low_hat (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) : Control P :=
  stepControl P n (fun k => ahat P (z k)) (fun k => bhat P (g k))
    (fun k => ((prop2_1_best_response P).1 (z k)).1)
    (fun k => ((prop2_1_best_response P).2.1 (g k)).1)
theorem low_hat_α (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ n) (s : ℝ)
    (hs : s ∈ Set.Ioc (low_τ P n k) (low_τ P n (k + 1))) (ω : PathSpace P.T) :
    (low_hat P n z g).α (clampT P s) ω = ahat P (z k) := by
  have hs0 : s ∈ Set.Icc 0 P.T :=
    ⟨(low_τ_nonneg P n k).trans hs.1.le, hs.2.trans (low_τ_le P n (k + 1) hk)⟩
  show ahat P (z (cellIdx P.T n (clampT P s : ℝ))) = _
  rw [low_clampT_coe P s hs0, low_cellIdx P n k s hs]
theorem low_hat_β (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (k : ℕ) (hk : k < 2 ^ n) (s : ℝ)
    (hs : s ∈ Set.Ioc (low_τ P n k) (low_τ P n (k + 1))) (ω : PathSpace P.T) :
    (low_hat P n z g).β (clampT P s) ω = bhat P (g k) := by
  have hs0 : s ∈ Set.Icc 0 P.T :=
    ⟨(low_τ_nonneg P n k).trans hs.1.le, hs.2.trans (low_τ_le P n (k + 1) hk)⟩
  show bhat P (g (cellIdx P.T n (clampT P s : ℝ))) = _
  rw [low_clampT_coe P s hs0, low_cellIdx P n k s hs]
theorem low_cell_congr {f : ℝ → ℝ} (P : Params N d) (n k : ℕ) (c : ℝ)
    (hf : ∀ s ∈ Set.Ioc (low_τ P n k) (low_τ P n (k + 1)), f s = c) :
    ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), f s = P.T / 2 ^ n * c := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => c), intervalIntegral.integral_const,
    smul_eq_mul, low_τ_succ_sub]
  refine Filter.Eventually.of_forall fun s hs => ?_
  rw [Set.uIoc_of_le (low_τ_mono P n k)] at hs
  exact hf s hs
theorem low_sumG_hat (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (ω : PathSpace P.T) :
    ∑ k ∈ Finset.range (2 ^ n),
      ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), low_G P (low_hat P n z g) (z k) (g k) s ω
      = low_C P n z g := by
  unfold low_C
  refine Finset.sum_congr rfl fun k hk => low_cell_congr P n k _ fun s hs => ?_
  have hk' := Finset.mem_range.1 hk
  unfold low_G low_Gmin
  rw [low_hat_α P n z g k hk' s hs, low_hat_β P n z g k hk' s hs]
  ring
theorem low_cons_hat (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P (low_hat P n z g) Q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-P.r * (low_xi P n z g ω +
      (∫ s in (0 : ℝ)..P.T, (P.κ * ω (clampT P s)
        - costRate P (low_hat P n z g) (clampT P s) ω))))) ∂Q = ENNReal.ofReal (-P.R0) := by
  obtain ⟨J, hJ⟩ := low_cons_cei P (low_hat P n z g) Q h n z
  rw [← mul_one (ENNReal.ofReal (-P.R0)), ← hJ,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [low_cons_repr P (low_hat P n z g) Q h n z g J] with ω hω
  rw [hω, ← ENNReal.ofReal_mul (by linarith [P.hR0]), low_sumG_hat, ← low_eL0,
    ← Real.exp_add]
  congr 2
  ring
theorem low_neg_le_R0 (P : Params N d) {x : ℝ≥0∞} (hx : ENNReal.ofReal (-P.R0) ≤ x) :
    -(x : EReal) ≤ (P.R0 : EReal) := by
  have h1 : -(x : EReal) ≤ -((ENNReal.ofReal (-P.R0) : ℝ≥0∞) : EReal) :=
    EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hx)
  rw [EReal.coe_ennreal_ofReal, max_eq_left (by linarith [P.hR0])] at h1
  simpa using h1
theorem low_JA_le (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z g : ℕ → ℝ) :
    JA P (low_xi P n z g) ν Q ≤ (P.R0 : EReal) :=
  low_neg_le_R0 P (low_cons_ge P ν Q h n z g)
theorem low_JA_hat (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P (low_hat P n z g) Q) :
    JA P (low_xi P n z g) (low_hat P n z g) Q = (P.R0 : EReal) := by
  unfold JA
  rw [low_cons_hat P n z g Q h, EReal.coe_ennreal_ofReal, max_eq_left (by linarith [P.hR0])]
  simp
theorem low_VA (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P (low_hat P n z g) Q) :
    VA P (low_xi P n z g) = (P.R0 : EReal) := by
  unfold VA
  apply le_antisymm
  · exact iSup₂_le fun ν Q' => iSup_le fun h' => low_JA_le P ν Q' h' n z g
  · rw [← low_JA_hat P n z g Q h]
    exact le_iSup₂_of_le (low_hat P n z g) Q (le_iSup_of_le h le_rfl)
theorem low_eval_meas (P : Params N d) (t : Set.Icc (0 : ℝ) P.T) :
    Measurable[canonFilt P.T (termT P)] (fun ω : PathSpace P.T => ω t) := by
  rw [measurable_iff_comap_le]
  change _ ≤ ⨆ (s : Set.Icc (0 : ℝ) P.T) (_ : s ≤ termT P),
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω s) inferInstance
  exact le_iSup₂_of_le (f := fun (s : Set.Icc (0 : ℝ) P.T) (_ : s ≤ termT P) =>
    MeasurableSpace.comap (fun ω : PathSpace P.T => ω s) inferInstance) t
    (show t ≤ termT P from t.2.2) le_rfl
theorem low_IX_meas (P : Params N d) : Measurable[canonFilt P.T (termT P)] (low_IX P) := by
  letI m : MeasurableSpace (PathSpace P.T) := canonFilt P.T (termT P)
  have hu : Measurable (Function.uncurry fun (s : ℝ) (ω : PathSpace P.T) => ω (clampT P s)) :=
    measurable_uncurry_of_continuous_of_measurable (fun ω => low_path_cont P ω)
      (fun s => low_eval_meas P (clampT P s))
  have hs : StronglyMeasurable (fun p : PathSpace P.T × ℝ => p.1 (clampT P p.2)) :=
    (hu.comp measurable_swap).stronglyMeasurable
  have := hs.integral_prod_right' (ν := volume.restrict (Set.Ioc (0 : ℝ) P.T))
  have e : low_IX P = fun ω => ∫ s, ω (clampT P s) ∂(volume.restrict (Set.Ioc 0 P.T)) := by
    funext ω; unfold low_IX; rw [intervalIntegral.integral_of_le P.hT.le]
  rw [e]; exact this.measurable
theorem low_dq_meas (P : Params N d) (s t : ℝ) (m : ℕ) :
    Measurable[canonFilt P.T (termT P)] (low_dq P s t m) := by
  unfold low_dq
  exact Finset.measurable_sum _ fun i _ =>
    ((low_eval_meas P _).sub (low_eval_meas P _)).pow_const 2
theorem low_xi_meas (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) :
    Measurable[canonFilt P.T (termT P)] (low_xi P n z g) := by
  unfold low_xi low_SZ low_PQ
  refine ((((measurable_const.add measurable_const).sub ((low_IX_meas P).const_mul _)).add
    (Finset.measurable_sum _ fun k _ =>
      ((low_eval_meas P _).sub (low_eval_meas P _)).const_mul _)).add
    ((Finset.measurable_sum _ fun k _ =>
      (Measurable.limsup fun m => low_dq_meas P _ _ m).const_mul _).const_mul _))
theorem low_abs_int_le {f : ℝ → ℝ} (C : ℝ) (a b : ℝ) (hf : ∀ s ∈ Set.uIoc a b, |f s| ≤ C) :
    |∫ s in a..b, f s| ≤ C * |b - a| := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := f)
    (C := C) (fun s hs => by rw [Real.norm_eq_abs]; exact hf s hs)
  rwa [Real.norm_eq_abs] at this
noncomputable def low_K0 (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) : ℝ :=
  |L0 P| + |low_C P n z g| + |P.κ| * (P.T * |P.X0| + P.T * (muBar P * P.Amax * P.T))
    + ∑ k ∈ Finset.range (2 ^ n), |z k| * (muBar P * P.Amax * (P.T / 2 ^ n))
    + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n),
        |g k + P.r * z k ^ 2| * ((∑ j, P.σ j ^ 2) * (P.T / 2 ^ n))
theorem low_K_abs (P : Params N d) (ν : Control P) (ω : PathSpace P.T) :
    |low_K P ν ω| ≤ P.T * (muBar P * P.Amax * P.T) := by
  unfold low_K
  have hT := P.hT
  have := low_abs_int_le (f := fun s => ∫ r in (0 : ℝ)..s, ∑ i, ν.α (clampT P r) ω i)
    (muBar P * P.Amax * P.T) 0 P.T ?_
  · rw [sub_zero, abs_of_pos hT] at this; linarith
  · intro s hs
    rw [Set.uIoc_of_le hT.le] at hs
    have h1 := low_abs_int_le (f := fun r => ∑ i, ν.α (clampT P r) ω i) (muBar P * P.Amax) 0 s
      (fun r _ => low_e_abs P ν r ω)
    have hA : 0 ≤ muBar P * P.Amax := le_trans (abs_nonneg _) (low_e_abs P ν 0 ω)
    rw [sub_zero, abs_of_pos hs.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hs.2 hA)
theorem low_bnd_abs (P : Params N d) (ν : Control P) (n : ℕ) (z g : ℕ → ℝ)
    (ω : PathSpace P.T) :
    |L0 P + low_C P n z g - P.κ * (P.T * P.X0 - low_K P ν ω)
      - ∑ k ∈ Finset.range (2 ^ n), z k *
          (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, ν.α (clampT P s) ω i)
      + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
          ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω)|
      ≤ low_K0 P n z g := by
  have hT := P.hT
  have hcell : ∀ k, |low_τ P n (k + 1) - low_τ P n k| = P.T / 2 ^ n := fun k => by
    rw [low_τ_succ_sub, abs_of_pos (by positivity)]
  have h1 : |P.κ * (P.T * P.X0 - low_K P ν ω)|
      ≤ |P.κ| * (P.T * |P.X0| + P.T * (muBar P * P.Amax * P.T)) := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (abs_sub _ _).trans (add_le_add ?_ (low_K_abs P ν ω))
    rw [abs_mul, abs_of_pos hT]
  have h2 : |∑ k ∈ Finset.range (2 ^ n), z k *
        (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, ν.α (clampT P s) ω i)|
      ≤ ∑ k ∈ Finset.range (2 ^ n), |z k| * (muBar P * P.Amax * (P.T / 2 ^ n)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := low_abs_int_le (muBar P * P.Amax) (low_τ P n k) (low_τ P n (k + 1))
      (fun s _ => low_e_abs P ν s ω)
    rwa [hcell] at this
  have h3 : |(1 / 2) * ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
          ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω)|
      ≤ (1 / 2) * ∑ k ∈ Finset.range (2 ^ n),
        |g k + P.r * z k ^ 2| * ((∑ j, P.σ j ^ 2) * (P.T / 2 ^ n)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := low_abs_int_le (∑ j, P.σ j ^ 2) (low_τ P n k) (low_τ P n (k + 1))
      (fun s _ => low_u_abs P ν s ω)
    rwa [hcell] at this
  unfold low_K0
  have a1 := abs_le.1 h1; have a2 := abs_le.1 h2; have a3 := abs_le.1 h3
  have a4 := le_abs_self (L0 P); have a5 := neg_abs_le (L0 P)
  have a6 := le_abs_self (low_C P n z g); have a7 := neg_abs_le (low_C P n z g)
  rw [abs_le]; constructor <;> linarith
theorem low_mom (P : Params N d) (ν : Control P) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P ν Q) (n : ℕ) (z g : ℕ → ℝ) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * low_xi P n z g ω)) ∂Q ≤
      ENNReal.ofReal (Real.exp (|c| * low_K0 P n z g)) *
        ENNReal.ofReal (Real.exp (c ^ 2 / 2 * ((∑ k ∈ Finset.range (2 ^ n), |z k|
          + |-P.κ| * P.T) ^ 2 * (∑ j, P.σ j ^ 2) * (P.T - 0)))) := by
  have := h.1
  obtain ⟨J, hI, hJT, hJ0⟩ := low_SI P ν Q h n z (-P.κ)
  have hexp := (mdOf P ν Q h).SI_expbound (low_phi_prog P ν Q h n z (-P.κ)) _
    (low_phi_abs P ν Q h n z (-P.κ)) hI (mdOf P ν Q h).t0 (mdOf P ν Q h).tT
    (show (0 : ℝ) ≤ P.T from P.hT.le) c Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, mul_one] at hexp
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (c * low_xi P n z g ω)) ∂Q
      ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (|c| * low_K0 P n z g)) *
          ENNReal.ofReal (Real.exp (c * (((mdOf P ν Q h).elemInt n (fun k _ => z k)
            (mdOf P ν Q h).tT ω + -P.κ * J (mdOf P ν Q h).tT ω)
          - ((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).t0 ω
            + -P.κ * J (mdOf P ν Q h).t0 ω)))) ∂Q := by
        refine lintegral_mono_ae ?_
        filter_upwards [low_xi_ae P ν Q h n z g, hJT, hJ0, h.2.1] with ω h1 h2 h3 h4
        have h2' : J (mdOf P ν Q h).tT ω = ∫ s in (0 : ℝ)..P.T,
            (driftCompensated P ν (clampT P s) ω - driftCompensated P ν (initT P) ω) := h2
        have h3' : J (mdOf P ν Q h).t0 ω = 0 := h3
        have hM0 : driftCompensated P ν (initT P) ω = 0 := by
          unfold driftCompensated; rw [h4]; simp [initT]
        have key : low_xi P n z g ω = (L0 P + low_C P n z g - P.κ * (P.T * P.X0 - low_K P ν ω)
            - ∑ k ∈ Finset.range (2 ^ n), z k *
                (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, ν.α (clampT P s) ω i)
            + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
                ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω))
            + (((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).tT ω
              + -P.κ * J (mdOf P ν Q h).tT ω)
            - ((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).t0 ω
              + -P.κ * J (mdOf P ν Q h).t0 ω)) := by
          rw [h1, low_IX_eq P ν Q h ω, ← h2', hM0, h3', low_elemInt_t0]
          ring
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.2
        rw [key, mul_add]
        have hb := low_bnd_abs P ν n z g ω
        have := le_abs_self (c * (L0 P + low_C P n z g - P.κ * (P.T * P.X0 - low_K P ν ω)
            - ∑ k ∈ Finset.range (2 ^ n), z k *
                (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, ν.α (clampT P s) ω i)
            + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
                ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P (ν.β (clampT P s) ω)))
        rw [abs_mul] at this
        have := mul_le_mul_of_nonneg_left hb (abs_nonneg c)
        linarith
    _ = ENNReal.ofReal (Real.exp (|c| * low_K0 P n z g)) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (c * (((mdOf P ν Q h).elemInt n (fun k _ => z k)
            (mdOf P ν Q h).tT ω + -P.κ * J (mdOf P ν Q h).tT ω)
          - ((mdOf P ν Q h).elemInt n (fun k _ => z k) (mdOf P ν Q h).t0 ω
            + -P.κ * J (mdOf P ν Q h).t0 ω)))) ∂Q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right hexp _
theorem low_contract (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) :
    IsContract P (low_xi P n z g) := by
  refine ⟨low_xi_meas P n z g, 2, by norm_num, ?_⟩
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · refine lt_of_le_of_lt (iSup₂_le fun ν Q => iSup_le fun h =>
      low_mom P ν Q h n z g (-P.r * 2)) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · refine lt_of_le_of_lt (iSup₂_le fun ν Q => iSup_le fun h =>
      low_mom P ν Q h n z g (P.p * 2)) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
theorem low_fubini (P : Params N d) {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ)
    (hB : ∀ s, |f s| ≤ B) :
    ∫ s in (0 : ℝ)..P.T, (∫ r in (0 : ℝ)..s, f r) = ∫ s in (0 : ℝ)..P.T, (P.T - s) * f s := by
  have hT := P.hT
  set μ := volume.restrict (Set.Ioc (0 : ℝ) P.T) with hμ
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
  have h1 : ∀ s ∈ Set.Ioc (0 : ℝ) P.T,
      (∫ r in (0 : ℝ)..s, f r) = ∫ r, (if r ≤ s then f r else 0) ∂μ := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs.1.le]
    have e : (fun r => if r ≤ s then f r else 0) = (Set.Iic s).indicator f := by
      ext r; simp [Set.indicator, Set.mem_Iic]
    rw [e, integral_indicator measurableSet_Iic, hμ, Measure.restrict_restrict measurableSet_Iic]
    congr 2
    ext r
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
    constructor
    · rintro ⟨h2, h1⟩; exact ⟨h1, h2, h1.trans hs.2⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1⟩
  rw [setIntegral_congr_fun measurableSet_Ioc h1]
  have hmeas : Measurable (Function.uncurry fun (s r : ℝ) => if r ≤ s then f r else 0) := by
    refine Measurable.ite ?_ (hf.comp measurable_snd) measurable_const
    exact measurableSet_le measurable_snd measurable_fst
  have hint : Integrable (Function.uncurry fun (s r : ℝ) => if r ≤ s then f r else 0)
      (μ.prod μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable B (Filter.Eventually.of_forall ?_)
    intro p
    simp only [Function.uncurry]
    split_ifs
    · rw [Real.norm_eq_abs]; exact hB _
    · simpa using (abs_nonneg (f 0)).trans (hB 0)
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  have e : (fun s => if r ≤ s then f r else 0) = (Set.Ici r).indicator (fun _ => f r) := by
    ext s; simp [Set.indicator, Set.mem_Ici]
  rw [e, integral_indicator measurableSet_Ici, hμ, Measure.restrict_restrict measurableSet_Ici,
    setIntegral_const]
  have e2 : Set.Ici r ∩ Set.Ioc 0 P.T = Set.Icc r P.T := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, hr.1.trans_le h1, h3⟩
  rw [e2, Real.volume_real_Icc_of_le hr.2, smul_eq_mul]
theorem low_obj_cell (P : Params N d) (zk gk a b : ℝ) :
    ∫ s in a..b, obj P s zk gk =
      (b - a) * (low_Gmin P zk gk - zk * ∑ i, ahat P zk i
        + (1 / 2) * ((gk + P.r * zk ^ 2) * sigmaSq P (bhat P gk))
        + P.h / 2 * sigmaSq P (bhat P gk))
      + delta P * (∫ s in a..b, (P.T - s) * ∑ i, ahat P zk i)
      + P.p / 2 * ∫ s in a..b, (zk + -delta P * (P.T - s)) ^ 2 * sigmaSq P (bhat P gk) := by
  have e : (fun s => obj P s zk gk) = fun s =>
      (low_Gmin P zk gk - zk * ∑ i, ahat P zk i
        + (1 / 2) * ((gk + P.r * zk ^ 2) * sigmaSq P (bhat P gk))
        + P.h / 2 * sigmaSq P (bhat P gk))
      + (delta P * ((P.T - s) * ∑ i, ahat P zk i)
        + P.p / 2 * ((zk + -delta P * (P.T - s)) ^ 2 * sigmaSq P (bhat P gk))) := by
    ext s; unfold obj qSB low_Gmin; ring
  have c1 : Continuous (fun s : ℝ => (P.T - s) * ∑ i, ahat P zk i) := by fun_prop
  have c2 : Continuous (fun s : ℝ => (zk + -delta P * (P.T - s)) ^ 2 * sigmaSq P (bhat P gk)) := by
    fun_prop
  have i1 : IntervalIntegrable (fun s : ℝ => delta P * ((P.T - s) * ∑ i, ahat P zk i))
      volume a b := (c1.const_mul _).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s : ℝ => P.p / 2 * ((zk + -delta P * (P.T - s)) ^ 2
      * sigmaSq P (bhat P gk))) volume a b := (c2.const_mul _).intervalIntegrable _ _
  have i12 : IntervalIntegrable (fun s : ℝ => delta P * ((P.T - s) * ∑ i, ahat P zk i)
      + P.p / 2 * ((zk + -delta P * (P.T - s)) ^ 2 * sigmaSq P (bhat P gk))) volume a b :=
    i1.add i2
  rw [e, intervalIntegral.integral_add intervalIntegrable_const i12,
    intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, smul_eq_mul]
  ring
theorem low_obj_sum (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) :
    ∫ s in (0 : ℝ)..P.T, obj P s (stepR P.T n z s) (stepR P.T n g s) =
      ∑ k ∈ Finset.range (2 ^ n), ∫ s in (low_τ P n k)..(low_τ P n (k + 1)),
        obj P s (z k) (g k) := by
  refine low_cells P n _ _ (fun k hk s hs => ?_) (fun k hk => ?_)
  · simp only [stepR]; rw [low_cellIdx P n k s hs]
  · exact Continuous.intervalIntegrable (by unfold obj qSB; fun_prop) _ _
theorem low_sum_alg (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (b f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 ^ n), ((P.T / 2 ^ n) * (low_Gmin P (z k) (g k)
        - z k * ∑ i, ahat P (z k) i
        + (1 / 2) * ((g k + P.r * z k ^ 2) * sigmaSq P (bhat P (g k)))
        + P.h / 2 * sigmaSq P (bhat P (g k))) + delta P * b k + P.p / 2 * f k)
    = ∑ k ∈ Finset.range (2 ^ n), P.T / 2 ^ n * low_Gmin P (z k) (g k)
      + delta P * ∑ k ∈ Finset.range (2 ^ n), b k
      - ∑ k ∈ Finset.range (2 ^ n), z k * (P.T / 2 ^ n * ∑ i, ahat P (z k) i)
      + (1 / 2) * ∑ k ∈ Finset.range (2 ^ n),
          (g k + P.r * z k ^ 2) * (P.T / 2 ^ n * sigmaSq P (bhat P (g k)))
      + P.h / 2 * ∑ k ∈ Finset.range (2 ^ n), P.T / 2 ^ n * sigmaSq P (bhat P (g k))
      + P.p / 2 * ∑ k ∈ Finset.range (2 ^ n), f k := by
  have e : ∀ k, (P.T / 2 ^ n) * (low_Gmin P (z k) (g k)
        - z k * ∑ i, ahat P (z k) i
        + (1 / 2) * ((g k + P.r * z k ^ 2) * sigmaSq P (bhat P (g k)))
        + P.h / 2 * sigmaSq P (bhat P (g k))) + delta P * b k + P.p / 2 * f k
      = P.T / 2 ^ n * low_Gmin P (z k) (g k) + delta P * b k
        - z k * (P.T / 2 ^ n * ∑ i, ahat P (z k) i)
        + (1 / 2) * ((g k + P.r * z k ^ 2) * (P.T / 2 ^ n * sigmaSq P (bhat P (g k))))
        + P.h / 2 * (P.T / 2 ^ n * sigmaSq P (bhat P (g k))) + P.p / 2 * f k := fun k => by ring
  rw [Finset.sum_congr rfl fun k _ => e k]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
theorem low_hat_e_cell (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (ω : PathSpace P.T) (k : ℕ)
    (hk : k < 2 ^ n) :
    ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), ∑ i, (low_hat P n z g).α (clampT P s) ω i
      = P.T / 2 ^ n * ∑ i, ahat P (z k) i :=
  low_cell_congr P n k _ fun s hs => by rw [low_hat_α P n z g k hk s hs]
theorem low_hat_u_cell (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (ω : PathSpace P.T) (k : ℕ)
    (hk : k < 2 ^ n) :
    ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P ((low_hat P n z g).β (clampT P s) ω)
      = P.T / 2 ^ n * sigmaSq P (bhat P (g k)) :=
  low_cell_congr P n k _ fun s hs => by rw [low_hat_β P n z g k hk s hs]
theorem low_hat_qvInt (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (ω : PathSpace P.T) :
    qvIntegral P (low_hat P n z g) P.T ω
      = ∑ k ∈ Finset.range (2 ^ n), P.T / 2 ^ n * sigmaSq P (bhat P (g k)) := by
  unfold qvIntegral
  rw [low_cells P n _ (fun k _ => sigmaSq P (bhat P (g k)))
    (fun k hk s hs => by rw [low_hat_β P n z g k hk s hs]) (fun _ _ => intervalIntegrable_const)]
  exact Finset.sum_congr rfl fun k _ => by
    rw [intervalIntegral.integral_const, smul_eq_mul, low_τ_succ_sub]
theorem low_hat_K (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (ω : PathSpace P.T) :
    low_K P (low_hat P n z g) ω = ∑ k ∈ Finset.range (2 ^ n),
      ∫ s in (low_τ P n k)..(low_τ P n (k + 1)), (P.T - s) * ∑ i, ahat P (z k) i := by
  unfold low_K
  rw [low_fubini P (low_e_meas P _ ω) _ (fun s => low_e_abs P _ s ω)]
  exact low_cells P n _ _ (fun k hk s hs => by rw [low_hat_α P n z g k hk s hs])
    (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)
theorem low_hat_qvD (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P (low_hat P n z g) Q) (c : ℝ) (ω : PathSpace P.T) :
    (mdOf P (low_hat P n z g) Q h).qv (low_phi P (low_hat P n z g) Q h n z c) 0 P.T ω
      = ∑ k ∈ Finset.range (2 ^ n), ∫ s in (low_τ P n k)..(low_τ P n (k + 1)),
          (z k + c * (P.T - s)) ^ 2 * sigmaSq P (bhat P (g k)) := by
  rw [low_qv_cells]
  refine Finset.sum_congr rfl fun k hk => intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun s hs => ?_
  rw [Set.uIoc_of_le (low_τ_mono P n k)] at hs
  rw [low_hat_β P n z g k (Finset.mem_range.1 hk) s hs]
theorem low_JP_int (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) (Q : Measure (PathSpace P.T))
    (h : IsAdmissible P (low_hat P n z g) Q) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (-P.p * (-low_xi P n z g ω
        - (∫ s in (0 : ℝ)..P.T, P.θ * ω (clampT P s))
        - P.h / 2 * qvIntegral P (low_hat P n z g) P.T ω))) ∂Q
      = ENNReal.ofReal (Real.exp (P.p * (L0 P - delta P * P.T * P.X0
          + ∫ s in (0 : ℝ)..P.T, obj P s (stepR P.T n z s) (stepR P.T n g s)))) := by
  have := h.1
  obtain ⟨J, hI, hJT, hJ0⟩ := low_SI P (low_hat P n z g) Q h n z (-delta P)
  have hcei := (mdOf P (low_hat P n z g) Q h).SI_cei
    (low_phi_prog P (low_hat P n z g) Q h n z (-delta P)) _
    (low_phi_abs P (low_hat P n z g) Q h n z (-delta P)) hI
    (mdOf P (low_hat P n z g) Q h).t0 (mdOf P (low_hat P n z g) Q h).tT
    (show (0 : ℝ) ≤ P.T from P.hT.le) P.p Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ] at hcei
  conv_rhs => rw [← mul_one (ENNReal.ofReal _), ← hcei]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [low_xi_ae P (low_hat P n z g) Q h n z g, hJT, hJ0, h.2.1] with ω h1 h2 h3 h4
  have h2' : J (mdOf P (low_hat P n z g) Q h).tT ω = ∫ s in (0 : ℝ)..P.T,
      (driftCompensated P (low_hat P n z g) (clampT P s) ω
        - driftCompensated P (low_hat P n z g) (initT P) ω) := h2
  have h3' : J (mdOf P (low_hat P n z g) Q h).t0 ω = 0 := h3
  have hM0 : driftCompensated P (low_hat P n z g) (initT P) ω = 0 := by
    unfold driftCompensated; rw [h4]; simp [initT]
  have hqv : (mdOf P (low_hat P n z g) Q h).qv (low_phi P (low_hat P n z g) Q h n z (-delta P))
      ((mdOf P (low_hat P n z g) Q h).t0 : ℝ) ((mdOf P (low_hat P n z g) Q h).tT : ℝ) ω = _ :=
    low_hat_qvD P n z g Q h (-delta P) ω
  have hθ : (∫ s in (0 : ℝ)..P.T, P.θ * ω (clampT P s)) = P.θ * low_IX P ω :=
    intervalIntegral.integral_const_mul _ _
  have hE : ∑ k ∈ Finset.range (2 ^ n), z k * (∫ s in (low_τ P n k)..(low_τ P n (k + 1)),
      ∑ i, (low_hat P n z g).α (clampT P s) ω i)
      = ∑ k ∈ Finset.range (2 ^ n), z k * (P.T / 2 ^ n * ∑ i, ahat P (z k) i) :=
    Finset.sum_congr rfl fun k hk => by rw [low_hat_e_cell P n z g ω k (Finset.mem_range.1 hk)]
  have hU : ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
      (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), sigmaSq P ((low_hat P n z g).β (clampT P s) ω))
      = ∑ k ∈ Finset.range (2 ^ n), (g k + P.r * z k ^ 2) *
          (P.T / 2 ^ n * sigmaSq P (bhat P (g k))) :=
    Finset.sum_congr rfl fun k hk => by rw [low_hat_u_cell P n z g ω k (Finset.mem_range.1 hk)]
  have hobj : ∫ s in (0 : ℝ)..P.T, obj P s (stepR P.T n z s) (stepR P.T n g s)
      = ∑ k ∈ Finset.range (2 ^ n), ((P.T / 2 ^ n) * (low_Gmin P (z k) (g k)
        - z k * ∑ i, ahat P (z k) i
        + (1 / 2) * ((g k + P.r * z k ^ 2) * sigmaSq P (bhat P (g k)))
        + P.h / 2 * sigmaSq P (bhat P (g k)))
        + delta P * (∫ s in (low_τ P n k)..(low_τ P n (k + 1)), (P.T - s) * ∑ i, ahat P (z k) i)
        + P.p / 2 * ∫ s in (low_τ P n k)..(low_τ P n (k + 1)),
            (z k + -delta P * (P.T - s)) ^ 2 * sigmaSq P (bhat P (g k))) := by
    rw [low_obj_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [low_obj_cell, low_τ_succ_sub]
  rw [hobj, low_sum_alg P n z g, h1, hθ, low_IX_eq P (low_hat P n z g) Q h ω, ← h2', hM0, h3',
    low_elemInt_t0, hqv, hE, hU, low_hat_qvInt, low_hat_K,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  unfold low_C delta
  ring
theorem lower_step (P : Params N d) (n : ℕ) (z g : ℕ → ℝ) :
    ((-Real.exp (P.p * (L0 P - delta P * P.T * P.X0
        + ∫ s in (0 : ℝ)..P.T, obj P s (stepR P.T n z s) (stepR P.T n g s))) : ℝ) : EReal)
      ≤ VSB P := by
  obtain ⟨Q, hQ⟩ := exists_adm_step P n (fun k => ahat P (z k)) (fun k => bhat P (g k))
    (fun k => ((prop2_1_best_response P).1 (z k)).1)
    (fun k => ((prop2_1_best_response P).2.1 (g k)).1)
  have h : IsAdmissible P (low_hat P n z g) Q := hQ
  have hVA := low_VA P n z g Q h
  have hopt : IsOptimalResponse P (low_xi P n z g) (low_hat P n z g) Q :=
    ⟨h, by rw [hVA, low_JA_hat P n z g Q h]⟩
  have hJP : JP P (low_xi P n z g) (low_hat P n z g) Q =
      ((-Real.exp (P.p * (L0 P - delta P * P.T * P.X0
        + ∫ s in (0 : ℝ)..P.T, obj P s (stepR P.T n z s) (stepR P.T n g s))) : ℝ) : EReal) := by
    unfold JP
    rw [low_JP_int P n z g Q h, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_pos _).le]
    simp
  unfold VSB
  rw [← hJP]
  exact le_iSup₂_of_le (low_xi P n z g) ⟨low_contract P n z g, hVA.symm ▸ le_rfl⟩
    (le_iSup₂_of_le (low_hat P n z g) Q (le_iSup_of_le hopt le_rfl))
end DRX
end DemandResponse.SecondBest


