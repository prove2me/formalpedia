-- Prove2me | Definitions.hex_4c.hex_a2.Def_DRSB_SILin
-- name    : DRSB_SILin
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:34:33.732956+00:00
-- url     : https://prove2.me/theorems/4ca2b59e-8c55-50e0-b27a-0492dfb6528f
-- title:
--   Existence and linearity of stochastic integrals
-- statement:
--   Existence of $\int\varphi\,dM$ for bounded progressive $\varphi$ (lagged cell averages and the Itô isometry), linearity, the integrals of constants and deterministic step functions, the integration-by-parts identity $\int_0^T(T-s)\,dM_s=\int_0^T(M_s-M_0)\,ds$, and locality on dyadic cells.
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Definitions.hex_89.hex_81.Def_DRSB_SIDef
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
namespace MD
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
theorem silin_grid_val (D : MD T 𝓕 Q) (n k : ℕ) (hk : k ≤ 2 ^ n) :
    ((D.grid n k : Set.Icc (0 : ℝ) T) : ℝ) = k * T / 2 ^ n := by
  have hT := D.hT
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
  unfold grid pr
  rw [Set.projIcc_of_mem]
  constructor
  · positivity
  · rw [div_le_iff₀ h2]; nlinarith
theorem silin_grid_mono (D : MD T 𝓕 Q) (n : ℕ) : Monotone (D.grid n) := by
  intro j k hjk
  unfold grid pr
  apply Set.monotone_projIcc
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have := D.hT
  gcongr
theorem silin_grid_zero (D : MD T 𝓕 Q) (n : ℕ) : D.grid n 0 = D.t0 := by
  apply Subtype.ext
  rw [silin_grid_val D n 0 (Nat.zero_le _)]
  simp [t0]
theorem silin_grid_top (D : MD T 𝓕 Q) (n : ℕ) : D.grid n (2 ^ n) = D.tT := by
  apply Subtype.ext
  rw [silin_grid_val D n _ le_rfl]
  simp [tT]
theorem silin_grid_le_tT (D : MD T 𝓕 Q) (n k : ℕ) : D.grid n k ≤ D.tT := by
  change ((D.grid n k : Set.Icc (0:ℝ) T) : ℝ) ≤ T
  exact (D.grid n k).2.2
theorem silin_grid_refine (D : MD T 𝓕 Q) (n p j : ℕ) :
    D.grid (n + p) (j * 2 ^ p) = D.grid n j := by
  unfold grid
  congr 1
  push_cast
  rw [pow_add]
  field_simp
theorem silin_grid_div_le (D : MD T 𝓕 Q) (n p k : ℕ) :
    D.grid n (k / 2 ^ p) ≤ D.grid (n + p) k := by
  rw [← silin_grid_refine D n p]
  apply silin_grid_mono
  exact Nat.div_mul_le_self k (2 ^ p)
theorem silin_grid_step (D : MD T 𝓕 Q) (n k : ℕ) (hk : k < 2 ^ n) :
    ((D.grid n (k + 1) : Set.Icc (0 : ℝ) T) : ℝ) - (D.grid n k : ℝ) = T / 2 ^ n := by
  rw [silin_grid_val D n (k + 1) hk, silin_grid_val D n k hk.le]
  push_cast; ring
theorem silin_cell_exists (hT : 0 < T) (n : ℕ) (s : ℝ) (hs0 : 0 < s) (hsT : s ≤ T) :
    ∃ k : ℕ, k < 2 ^ n ∧ (k : ℝ) * T / 2 ^ n < s ∧ s ≤ ((k : ℝ) + 1) * T / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  set x : ℝ := s * 2 ^ n / T with hx
  have hx0 : 0 < x := by positivity
  have hxle : x ≤ 2 ^ n := by
    rw [hx, div_le_iff₀ hT]; nlinarith
  have hc1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  obtain ⟨c, hc⟩ : ∃ c, ⌈x⌉₊ = c + 1 := ⟨⌈x⌉₊ - 1, by omega⟩
  have hle : x ≤ (c : ℝ) + 1 := by
    have := Nat.le_ceil x; rw [hc] at this; push_cast at this; linarith
  have hcx : (c : ℝ) < x := by
    have := Nat.ceil_lt_add_one hx0.le; rw [hc] at this; push_cast at this; linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have : ⌈x⌉₊ ≤ 2 ^ n := Nat.ceil_le.mpr (by exact_mod_cast hxle)
    rw [hc] at this; omega
  · rw [div_lt_iff₀ h2]
    calc (c : ℝ) * T < x * T := by nlinarith
      _ = s * 2 ^ n := by rw [hx]; field_simp
  · rw [le_div_iff₀ h2]
    calc s * 2 ^ n = x * T := by rw [hx]; field_simp
      _ ≤ _ := by nlinarith
theorem silin_simpleEval_cell (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (k : ℕ) (hk : k < 2 ^ n)
    (s : Set.Icc (0 : ℝ) T) (h1 : (k : ℝ) * T / 2 ^ n < s) (h2 : (s : ℝ) ≤ ((k : ℝ) + 1) * T / 2 ^ n)
    (ω : Ω) : D.simpleEval n ξ s ω = ξ k ω := by
  unfold simpleEval
  have gk : ((D.grid n k : Set.Icc (0:ℝ) T) : ℝ) = k * T / 2 ^ n := silin_grid_val D n k hk.le
  have gk1 : ((D.grid n (k+1) : Set.Icc (0:ℝ) T) : ℝ) = ((k : ℝ) + 1) * T / 2 ^ n := by
    rw [silin_grid_val D n (k+1) hk]; push_cast; ring
  rw [Finset.sum_eq_single k]
  · rw [if_pos]
    constructor
    · rw [← Subtype.coe_lt_coe, gk]; exact h1
    · rw [← Subtype.coe_le_coe, gk1]; exact h2
  · intro j _ hjk
    rw [if_neg]
    rintro ⟨hj1, hj2⟩
    rcases Nat.lt_or_gt_of_ne hjk with h | h
    · have := silin_grid_mono D n (show j + 1 ≤ k by omega)
      have h3 : (s : ℝ) ≤ ((D.grid n k : Set.Icc (0:ℝ) T) : ℝ) :=
        le_trans (Subtype.coe_le_coe.mpr hj2) (Subtype.coe_le_coe.mpr this)
      rw [gk] at h3; linarith
    · have := silin_grid_mono D n (show k + 1 ≤ j by omega)
      have h3 : ((D.grid n (k+1) : Set.Icc (0:ℝ) T) : ℝ) < s :=
        lt_of_le_of_lt (Subtype.coe_le_coe.mpr this) (Subtype.coe_lt_coe.mpr hj1)
      rw [gk1] at h3; linarith
  · intro hk'; exact absurd (Finset.mem_range.mpr hk) hk'
theorem silin_simpleEval_zero (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (s : Set.Icc (0 : ℝ) T) (hs : (s : ℝ) ≤ 0) (ω : Ω) : D.simpleEval n ξ s ω = 0 := by
  unfold simpleEval
  apply Finset.sum_eq_zero
  intro k _
  rw [if_neg]
  rintro ⟨h1, _⟩
  have := (D.grid n k).2.1
  have h1' : ((D.grid n k : Set.Icc (0:ℝ) T) : ℝ) < s := h1
  linarith
theorem silin_simpleEval_refine (D : MD T 𝓕 Q) (n p : ℕ) (ξ : ℕ → Ω → ℝ) :
    D.simpleEval (n + p) (fun k => ξ (k / 2 ^ p)) = D.simpleEval n ξ := by
  funext s ω
  by_cases hs : (s : ℝ) ≤ 0
  · rw [silin_simpleEval_zero D _ _ s hs, silin_simpleEval_zero D _ _ s hs]
  push Not at hs
  obtain ⟨k, hk, h1, h2⟩ := silin_cell_exists D.hT (n + p) s hs s.2.2
  rw [silin_simpleEval_cell D (n + p) _ k hk s h1 h2]
  have hT := D.hT
  have hp : (0:ℝ) < 2 ^ p := by positivity
  have hn : (0:ℝ) < 2 ^ n := by positivity
  have hj : k / 2 ^ p < 2 ^ n := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [← pow_add]; exact hk
  have hdm : (k / 2 ^ p) * 2 ^ p ≤ k := Nat.div_mul_le_self k (2 ^ p)
  have hdm2 : k < (k / 2 ^ p + 1) * 2 ^ p := by
    have h1 := Nat.div_add_mod k (2 ^ p)
    have h2 := Nat.mod_lt k (show 0 < 2 ^ p by positivity)
    nlinarith
  have hdm' : ((k / 2 ^ p : ℕ) : ℝ) * 2 ^ p ≤ k := by exact_mod_cast hdm
  have hdm2' : (k : ℝ) + 1 ≤ ((k / 2 ^ p : ℕ) + 1 : ℝ) * 2 ^ p := by
    have : k + 1 ≤ (k / 2 ^ p + 1) * 2 ^ p := hdm2
    exact_mod_cast this
  symm
  apply silin_simpleEval_cell D n ξ _ hj s
  · calc ((k / 2 ^ p : ℕ) : ℝ) * T / 2 ^ n = ((k / 2 ^ p : ℕ) : ℝ) * 2 ^ p * T / 2 ^ (n + p) := by
          rw [pow_add]; field_simp
      _ ≤ k * T / 2 ^ (n + p) := by gcongr
      _ < s := h1
  · calc (s : ℝ) ≤ ((k : ℝ) + 1) * T / 2 ^ (n + p) := h2
      _ ≤ ((k / 2 ^ p : ℕ) + 1 : ℝ) * 2 ^ p * T / 2 ^ (n + p) := by gcongr
      _ = _ := by rw [pow_add]; field_simp
theorem silin_sum_refine (m q : ℕ) (hq : 0 < q) (f g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m * q), f (k / q) * (g (k + 1) - g k) =
      ∑ j ∈ Finset.range m, f j * (g ((j + 1) * q) - g (j * q)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m + 1) * q = m * q + q by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have h1 : ∀ i ∈ Finset.range q, f ((m * q + i) / q) * (g (m * q + i + 1) - g (m * q + i))
        = f m * (g (m * q + (i + 1)) - g (m * q + i)) := by
      intro i hi
      have : (m * q + i) / q = m := by
        rw [show m * q + i = q * m + i by ring, Nat.mul_add_div hq,
          Nat.div_eq_of_lt (Finset.mem_range.mp hi)]
        simp
      rw [this]; ring_nf
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i => g (m * q + i))]
    congr 2
    ring_nf
theorem silin_elemInt_refine (D : MD T 𝓕 Q) (n p : ℕ) (ξ : ℕ → Ω → ℝ) :
    D.elemInt (n + p) (fun k => ξ (k / 2 ^ p)) = D.elemInt n ξ := by
  funext t ω
  unfold elemInt
  rw [pow_add, silin_sum_refine (2 ^ n) (2 ^ p) (by positivity) (fun j => ξ j ω)
    (fun k => D.M (min (D.grid (n + p) k) t) ω)]
  apply Finset.sum_congr rfl
  intro j _
  rw [silin_grid_refine, silin_grid_refine]
theorem silin_elemInt_add (D : MD T 𝓕 Q) (n : ℕ) (ξ ζ : ℕ → Ω → ℝ) (t : Set.Icc (0 : ℝ) T)
    (ω : Ω) :
    D.elemInt n (fun k ω => ξ k ω + ζ k ω) t ω = D.elemInt n ξ t ω + D.elemInt n ζ t ω := by
  unfold elemInt; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring
theorem silin_elemInt_smul (D : MD T 𝓕 Q) (n : ℕ) (c : ℝ) (ξ : ℕ → Ω → ℝ)
    (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.elemInt n (fun k ω => c * ξ k ω) t ω = c * D.elemInt n ξ t ω := by
  unfold elemInt; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
theorem silin_simpleEval_add (D : MD T 𝓕 Q) (n : ℕ) (ξ ζ : ℕ → Ω → ℝ) (t : Set.Icc (0 : ℝ) T)
    (ω : Ω) :
    D.simpleEval n (fun k ω => ξ k ω + ζ k ω) t ω = D.simpleEval n ξ t ω + D.simpleEval n ζ t ω := by
  unfold simpleEval; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros
  split_ifs <;> ring
theorem silin_simpleEval_smul (D : MD T 𝓕 Q) (n : ℕ) (c : ℝ) (ξ : ℕ → Ω → ℝ)
    (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.simpleEval n (fun k ω => c * ξ k ω) t ω = c * D.simpleEval n ξ t ω := by
  unfold simpleEval; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros
  split_ifs <;> ring
theorem silin_enorm_sq (x : ℝ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg x), sq_abs]
theorem silin_enorm_add_sq (x y : ℝ) : ‖x + y‖ₑ ^ 2 ≤ 2 * ‖x‖ₑ ^ 2 + 2 * ‖y‖ₑ ^ 2 := by
  rw [silin_enorm_sq, silin_enorm_sq, silin_enorm_sq]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (x - y)]
theorem silin_mart_orth [IsProbabilityMeasure Q] {N : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hN : Martingale N 𝓕 Q) {s t : Set.Icc (0 : ℝ) T} (hst : s ≤ t) {Y : Ω → ℝ}
    (hY : StronglyMeasurable[𝓕 s] Y) (h1 : Integrable (fun ω => Y ω * N t ω) Q) :
    ∫ ω, Y ω * N t ω ∂Q = ∫ ω, Y ω * N s ω ∂Q := by
  have hpull := condExp_mul_of_stronglyMeasurable_left (μ := Q) (m := 𝓕 s) hY h1
    (hN.integrable t)
  rw [← integral_condExp (𝓕.le s) (f := fun ω => Y ω * N t ω)]
  have h2 : Q[fun ω => Y ω * N t ω|𝓕 s] =ᵐ[Q] fun ω => Y ω * N s ω := by
    refine hpull.trans ?_
    filter_upwards [hN.condExp_ae_eq hst] with ω hω
    simp [hω]
  exact integral_congr_ae h2
theorem silin_A_eq (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    (∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω) = D.A t ω := rfl
theorem silin_A_sm (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[𝓕 t] (fun ω => D.A t ω) := by
  have h1 := D.mart2.1 t
  have h2 := D.mart.1 t
  have : (fun ω => D.A t ω) = fun ω => D.M t ω ^ 2 -
      (D.M t ω ^ 2 - ∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω) := by
    funext ω; rw [silin_A_eq]; ring
  rw [this]
  exact (h2.pow 2).sub h1
theorem silin_prog_joint (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (i : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[(𝓕 i).prod (inferInstance : MeasurableSpace ℝ)]
      (fun p : Ω × ℝ => φ (D.pr (min p.2 (i : ℝ))) p.1) := by
  have h := hφ i
  let g : Ω × ℝ → Set.Iic i × Ω := fun p =>
    (⟨D.pr (min p.2 (i : ℝ)), by
      change D.pr (min p.2 (i : ℝ)) ≤ i
      rw [← Subtype.coe_le_coe]
      unfold pr
      rw [Set.projIcc]
      simp only
      apply max_le i.2.1
      exact min_le_of_right_le (min_le_right _ _)⟩, p.1)
  have hg : @Measurable _ _ ((𝓕 i).prod (inferInstance : MeasurableSpace ℝ))
      (Subtype.instMeasurableSpace.prod (𝓕 i)) g := by
    have hc : Continuous fun x : ℝ => D.pr (min x (i : ℝ)) :=
      continuous_projIcc.comp (continuous_id.min continuous_const)
    have h1 : @Measurable (Ω × ℝ) ℝ ((𝓕 i).prod (inferInstance : MeasurableSpace ℝ)) _ Prod.snd :=
      @measurable_snd Ω ℝ (𝓕 i) _
    have h2 : @Measurable (Ω × ℝ) Ω ((𝓕 i).prod (inferInstance : MeasurableSpace ℝ)) (𝓕 i)
        Prod.fst := @measurable_fst Ω ℝ (𝓕 i) _
    exact (Measurable.subtype_mk (hc.measurable.comp h1)).prodMk h2
  exact h.comp_measurable hg
theorem silin_prog_joint_T (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) :
    StronglyMeasurable (fun p : Ω × ℝ => φ (D.pr p.2) p.1) := by
  have h := (silin_prog_joint D hφ D.tT).mono (sup_le_sup (MeasurableSpace.comap_mono (𝓕.le _)) le_rfl)
  have heq : (fun p : Ω × ℝ => φ (D.pr (min p.2 (D.tT : ℝ))) p.1) = fun p => φ (D.pr p.2) p.1 := by
    funext p
    have : D.pr (min p.2 (D.tT : ℝ)) = D.pr p.2 := by
      apply Subtype.ext
      unfold pr
      simp only [Set.projIcc, tT]
      rcases le_total p.2 T with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; simp [h]
    rw [this]
  rw [heq] at h
  exact h
theorem silin_section_meas (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (ω : Ω) : Measurable (fun r : ℝ => φ (D.pr r) ω) :=
  (silin_prog_joint_T D hφ).measurable.comp measurable_prodMk_left
theorem silin_a_intervalIntegrable (D : MD T 𝓕 Q) (ω : Ω) (u v : ℝ) :
    IntervalIntegrable (fun r => D.a (D.pr r) ω) volume u v := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (M := D.S)
  · exact ((measure_mono Set.uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top).ne
  · exact (silin_section_meas D D.a_prog ω).aestronglyMeasurable
  · filter_upwards with r
    rw [Real.norm_eq_abs, abs_of_nonneg (D.a_nonneg _ _)]
    exact D.a_le _ _
theorem silin_A_diff (D : MD T 𝓕 Q) (u v : ℝ) (huv : u ≤ v) (ω : Ω) :
    0 ≤ D.A v ω - D.A u ω ∧ D.A v ω - D.A u ω ≤ D.S * (v - u) := by
  unfold A
  rw [intervalIntegral.integral_interval_sub_left (silin_a_intervalIntegrable D ω _ _)
    (silin_a_intervalIntegrable D ω _ _)]
  constructor
  · exact intervalIntegral.integral_nonneg huv (fun r _ => D.a_nonneg _ _)
  · have := intervalIntegral.integral_mono_on huv (silin_a_intervalIntegrable D ω u v)
      (intervalIntegrable_const (c := D.S)) (fun r _ => D.a_le (D.pr r) ω)
    simpa [mul_comm] using this
theorem silin_A_le (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    0 ≤ D.A t ω ∧ D.A t ω ≤ D.S * T := by
  have h := silin_A_diff D 0 t t.2.1 ω
  have h0 : D.A 0 ω = 0 := by simp [A]
  rw [h0, sub_zero] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hS : 0 ≤ D.S := (D.a_nonneg D.t0 ω).trans (D.a_le _ _)
  have := t.2.2
  nlinarith
theorem silin_M_memLp [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) :
    MemLp (D.M t) 2 Q := by
  have hsm : StronglyMeasurable (D.M t) := (D.mart.1 t).mono (𝓕.le t)
  rw [memLp_two_iff_integrable_sq hsm.aestronglyMeasurable]
  have h1 := D.mart2.integrable t
  have hA : Integrable (fun ω => D.A t ω) Q := by
    apply Integrable.of_bound (C := D.S * T) ((silin_A_sm D t).mono (𝓕.le t)).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (silin_A_le D t ω).1]
    exact (silin_A_le D t ω).2
  refine (h1.add hA).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  rw [← silin_A_eq]
  ring
theorem silin_bdd_memLp [IsProbabilityMeasure Q] {Z g : Ω → ℝ} (hZ : AEStronglyMeasurable Z Q)
    (C : ℝ) (hC : ∀ ω, |Z ω| ≤ C) (hg : MemLp g 2 Q) : MemLp (fun ω => Z ω * g ω) 2 Q := by
  refine (hg.const_mul C).of_le (hZ.mul hg.1) (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC ω)
  rw [abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _)
theorem silin_isoA [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {s u : Set.Icc (0 : ℝ) T}
    (hsu : s ≤ u) {Z : Ω → ℝ} (hZ : StronglyMeasurable[𝓕 s] Z) (C : ℝ)
    (hC : ∀ ω, |Z ω| ≤ C) :
    ∫ ω, Z ω * (D.M u ω - D.M s ω) ^ 2 ∂Q = ∫ ω, Z ω * (D.A u ω - D.A s ω) ∂Q := by
  have hZm : AEStronglyMeasurable Z Q := (hZ.mono (𝓕.le s)).aestronglyMeasurable
  have hb : ∀ᵐ ω ∂Q, ‖Z ω‖ ≤ C := Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hC ω
  set N2 : Set.Icc (0 : ℝ) T → Ω → ℝ := fun t ω => D.M t ω ^ 2 -
    ∫ s in (0 : ℝ)..(t : ℝ), D.a (Set.projIcc 0 T D.hT.le s) ω with hN2
  have hMs := silin_M_memLp D s
  have hMu := silin_M_memLp D u
  have iN2u : Integrable (fun ω => Z ω * N2 u ω) Q := (D.mart2.integrable u).bdd_mul hZm hb
  have iN2s : Integrable (fun ω => Z ω * N2 s ω) Q := (D.mart2.integrable s).bdd_mul hZm hb
  have hYs : MemLp (fun ω => Z ω * D.M s ω) 2 Q := silin_bdd_memLp hZm C hC hMs
  have iYu : Integrable (fun ω => (Z ω * D.M s ω) * D.M u ω) Q := hYs.integrable_mul hMu
  have iYs : Integrable (fun ω => (Z ω * D.M s ω) * D.M s ω) Q := hYs.integrable_mul hMs
  have o1 := silin_mart_orth D.mart2 hsu hZ iN2u
  have o2 := silin_mart_orth D.mart hsu (hZ.mul (D.mart.1 s)) iYu
  have hA : ∀ t : Set.Icc (0 : ℝ) T, ∀ ω, N2 t ω = D.M t ω ^ 2 - D.A t ω := fun t ω => rfl
  have key : ∀ ω, Z ω * (D.M u ω - D.M s ω) ^ 2 = (Z ω * N2 u ω - Z ω * N2 s ω)
      - 2 * ((Z ω * D.M s ω) * D.M u ω - (Z ω * D.M s ω) * D.M s ω)
      + Z ω * (D.A u ω - D.A s ω) := by
    intro ω; rw [hA, hA]; ring
  have iA : Integrable (fun ω => Z ω * (D.A u ω - D.A s ω)) Q := by
    refine Integrable.bdd_mul (c := C) ?_ hZm hb
    apply Integrable.of_bound (C := 2 * (D.S * T))
    · exact (((silin_A_sm D u).mono (𝓕.le u)).sub
        ((silin_A_sm D s).mono (𝓕.le s))).aestronglyMeasurable
    · filter_upwards with ω
      have := silin_A_le D u ω; have := silin_A_le D s ω
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have h12 : Integrable (fun ω => (Z ω * N2 u ω - Z ω * N2 s ω)) Q := iN2u.sub iN2s
  have h22 : Integrable (fun ω => (-2) * ((Z ω * D.M s ω) * D.M u ω
      - (Z ω * D.M s ω) * D.M s ω)) Q := (iYu.sub iYs).const_mul (-2)
  have e1 : ∫ ω, (Z ω * N2 u ω - Z ω * N2 s ω) ∂Q = 0 := by
    rw [integral_sub iN2u iN2s]; exact sub_eq_zero.mpr o1
  have e2 : ∫ ω, (-2) * ((Z ω * D.M s ω) * D.M u ω - (Z ω * D.M s ω) * D.M s ω) ∂Q = 0 := by
    have o2' : ∫ ω, Z ω * D.M s ω * D.M u ω ∂Q = ∫ ω, Z ω * D.M s ω * D.M s ω ∂Q := o2
    rw [integral_const_mul, integral_sub iYu iYs, o2']; simp
  calc ∫ ω, Z ω * (D.M u ω - D.M s ω) ^ 2 ∂Q
      = ∫ ω, (((Z ω * N2 u ω - Z ω * N2 s ω) + (-2) * ((Z ω * D.M s ω) * D.M u ω
          - (Z ω * D.M s ω) * D.M s ω)) + Z ω * (D.A u ω - D.A s ω)) ∂Q := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        simp only; rw [key]; ring
    _ = (∫ ω, (Z ω * N2 u ω - Z ω * N2 s ω) ∂Q + ∫ ω, (-2) * ((Z ω * D.M s ω) * D.M u ω
          - (Z ω * D.M s ω) * D.M s ω) ∂Q) + ∫ ω, Z ω * (D.A u ω - D.A s ω) ∂Q := by
        have hsum : Integrable (fun ω => (Z ω * N2 u ω - Z ω * N2 s ω)
          + (-2) * ((Z ω * D.M s ω) * D.M u ω - (Z ω * D.M s ω) * D.M s ω)) Q := h12.add h22
        rw [integral_add hsum iA, integral_add h12 h22]
    _ = _ := by rw [e1, e2]; ring
theorem silin_iso_real [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (n : ℕ) (ζ : ℕ → Ω → ℝ)
    (hζ : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ζ k)) (C : ℝ) (hC : ∀ k ω, |ζ k ω| ≤ C)
    (t : Set.Icc (0 : ℝ) T) :
    MemLp (D.elemInt n ζ t) 2 Q ∧
      ∫ ω, D.elemInt n ζ t ω ^ 2 ∂Q ≤
        ∑ k ∈ Finset.range (2 ^ n), D.S * (T / 2 ^ n) * ∫ ω, ζ k ω ^ 2 ∂Q := by
  set g := D.grid n
  set X : ℕ → Ω → ℝ := fun k ω => ζ k ω * (D.M (min (g (k + 1)) t) ω - D.M (min (g k) t) ω)
    with hX
  set P : ℕ → Ω → ℝ := fun m ω => ∑ k ∈ Finset.range m, X k ω with hP
  haveI := nonempty_of_isProbabilityMeasure Q
  have hS : 0 ≤ D.S := (D.a_nonneg D.t0 (Classical.arbitrary _)).trans (D.a_le _ _)
  have hT := D.hT
  have hgm : ∀ i j, i ≤ j → g i ≤ g j := fun i j h => silin_grid_mono D n h
  have hXm : ∀ k, StronglyMeasurable[𝓕 (g (k + 1))] (X k) := by
    intro k
    have h1 : StronglyMeasurable[𝓕 (g (k + 1))] (ζ k) :=
      (hζ k).mono (𝓕.mono (hgm _ _ (Nat.le_succ k)))
    have h2 : StronglyMeasurable[𝓕 (g (k + 1))] (D.M (min (g (k + 1)) t)) :=
      (D.mart.1 _).mono (𝓕.mono (min_le_left _ _))
    have h3 : StronglyMeasurable[𝓕 (g (k + 1))] (D.M (min (g k) t)) :=
      (D.mart.1 _).mono (𝓕.mono ((min_le_left _ _).trans (hgm _ _ (Nat.le_succ k))))
    exact h1.mul (h2.sub h3)
  have hXL : ∀ k, MemLp (X k) 2 Q := fun k =>
    silin_bdd_memLp ((hζ k).mono (𝓕.le _)).aestronglyMeasurable C (hC k)
      ((silin_M_memLp D _).sub (silin_M_memLp D _))
  have hζ2 : ∀ k, Integrable (fun ω => ζ k ω ^ 2) Q := fun k => by
    apply Integrable.of_bound (C := C ^ 2) (((hζ k).mono (𝓕.le _)).pow 2).aestronglyMeasurable
    filter_upwards with ω
    have := pow_le_pow_left₀ (abs_nonneg (ζ k ω)) (hC k ω) 2
    rw [sq_abs] at this
    have h0 : (0:ℝ) ≤ ζ k ω ^ 2 := sq_nonneg _
    simpa [Real.norm_eq_abs, abs_of_nonneg h0] using this
  have claim : ∀ m, m ≤ 2 ^ n → MemLp (P m) 2 Q ∧ StronglyMeasurable[𝓕 (g m)] (P m) ∧
      ∫ ω, P m ω ^ 2 ∂Q ≤ ∑ k ∈ Finset.range m, D.S * (T / 2 ^ n) * ∫ ω, ζ k ω ^ 2 ∂Q := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [hP, Finset.range_zero, Finset.sum_empty]
      refine ⟨?_, stronglyMeasurable_const, by simp⟩
      exact memLp_const 0 |>.congr_norm (by fun_prop) (Filter.Eventually.of_forall fun _ => rfl)
    | succ m ih =>
      intro hm
      obtain ⟨hPL, hPm, hPi⟩ := ih (by omega)
      have hstep : P (m + 1) = fun ω => P m ω + X m ω := by
        funext ω; simp only [hP, Finset.sum_range_succ]
      have hPX : ∫ ω, P m ω * X m ω ∂Q = 0 := by
        by_cases htg : t ≤ g m
        · have h0 : ∀ ω, X m ω = 0 := by
            intro ω
            simp only [hX]
            rw [min_eq_right (htg.trans (hgm _ _ (Nat.le_succ m))), min_eq_right htg]; ring
          simp [h0]
        · push Not at htg
          have hmin : min (g m) t = g m := min_eq_left htg.le
          set u := min (g (m + 1)) t
          have hgu : g m ≤ u := le_min (hgm _ _ (Nat.le_succ m)) htg.le
          have hY : StronglyMeasurable[𝓕 (g m)] (fun ω => P m ω * ζ m ω) := hPm.mul (hζ m)
          have hYL : MemLp (fun ω => ζ m ω * P m ω) 2 Q :=
            silin_bdd_memLp ((hζ m).mono (𝓕.le _)).aestronglyMeasurable C (hC m) hPL
          have hYL' : MemLp (fun ω => P m ω * ζ m ω) 2 Q := by
            simpa [mul_comm] using hYL
          have i1 : Integrable (fun ω => P m ω * ζ m ω * D.M u ω) Q :=
            hYL'.integrable_mul (silin_M_memLp D u)
          have i2 : Integrable (fun ω => P m ω * ζ m ω * D.M (g m) ω) Q :=
            hYL'.integrable_mul (silin_M_memLp D _)
          have o := silin_mart_orth D.mart hgu hY i1
          calc ∫ ω, P m ω * X m ω ∂Q
              = ∫ ω, (P m ω * ζ m ω * D.M u ω - P m ω * ζ m ω * D.M (g m) ω) ∂Q := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
                simp only [hX, hmin]; ring
            _ = 0 := by rw [integral_sub i1 i2, o]; ring
      have hX2 : ∫ ω, X m ω ^ 2 ∂Q ≤ D.S * (T / 2 ^ n) * ∫ ω, ζ m ω ^ 2 ∂Q := by
        have hr : 0 ≤ D.S * (T / 2 ^ n) * ∫ ω, ζ m ω ^ 2 ∂Q :=
          mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
        by_cases htg : t ≤ g m
        · have h0 : ∀ ω, X m ω = 0 := by
            intro ω
            simp only [hX]
            rw [min_eq_right (htg.trans (hgm _ _ (Nat.le_succ m))), min_eq_right htg]; ring
          simp [h0, hr]
        · push Not at htg
          have hmin : min (g m) t = g m := min_eq_left htg.le
          set u := min (g (m + 1)) t
          have hgu : g m ≤ u := le_min (hgm _ _ (Nat.le_succ m)) htg.le
          have hZ2 : StronglyMeasurable[𝓕 (g m)] (fun ω => ζ m ω ^ 2) := (hζ m).pow 2
          have hb2 : ∀ ω, |ζ m ω ^ 2| ≤ C ^ 2 := fun ω => by
            rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hC m ω) 2
          have iso := silin_isoA D hgu hZ2 (C ^ 2) hb2
          have hstepg : ((u : Set.Icc (0:ℝ) T) : ℝ) - (g m : ℝ) ≤ T / 2 ^ n := by
            have := silin_grid_step D n m (by omega)
            have : ((u : Set.Icc (0:ℝ) T) : ℝ) ≤ (g (m + 1) : ℝ) := min_le_left _ _
            linarith
          calc ∫ ω, X m ω ^ 2 ∂Q = ∫ ω, ζ m ω ^ 2 * (D.M u ω - D.M (g m) ω) ^ 2 ∂Q := by
                refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
                simp only [hX, hmin]; ring
            _ = ∫ ω, ζ m ω ^ 2 * (D.A u ω - D.A (g m) ω) ∂Q := iso
            _ ≤ ∫ ω, D.S * (T / 2 ^ n) * ζ m ω ^ 2 ∂Q := by
                apply integral_mono_of_nonneg
                · exact Filter.Eventually.of_forall fun ω => mul_nonneg (sq_nonneg _)
                    (silin_A_diff D _ _ hgu ω).1
                · exact (hζ2 m).const_mul _
                · refine Filter.Eventually.of_forall fun ω => ?_
                  have := (silin_A_diff D _ _ hgu ω).2
                  have h1 : D.A u ω - D.A (g m) ω ≤ D.S * (T / 2 ^ n) :=
                    this.trans (mul_le_mul_of_nonneg_left hstepg hS)
                  simp only
                  nlinarith [sq_nonneg (ζ m ω)]
            _ = _ := integral_const_mul _ _
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep]; exact hPL.add (hXL m)
      · rw [hstep]
        exact (hPm.mono (𝓕.mono (hgm _ _ (Nat.le_succ m)))).add (hXm m)
      · rw [hstep, Finset.sum_range_succ]
        have iP : Integrable (fun ω => P m ω ^ 2) Q := hPL.integrable_sq
        have iX : Integrable (fun ω => X m ω ^ 2) Q := (hXL m).integrable_sq
        have iPX : Integrable (fun ω => 2 * (P m ω * X m ω)) Q :=
          (hPL.integrable_mul (hXL m)).const_mul 2
        calc ∫ ω, (P m ω + X m ω) ^ 2 ∂Q
            = ∫ ω, (P m ω ^ 2 + 2 * (P m ω * X m ω) + X m ω ^ 2) ∂Q := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_); ring
          _ = ∫ ω, P m ω ^ 2 ∂Q + 2 * ∫ ω, P m ω * X m ω ∂Q + ∫ ω, X m ω ^ 2 ∂Q := by
              have hsum : Integrable (fun ω => P m ω ^ 2 + 2 * (P m ω * X m ω)) Q := iP.add iPX
              rw [integral_add hsum iX, integral_add iP iPX, integral_const_mul]
          _ ≤ _ := by rw [hPX]; linarith
  obtain ⟨h1, -, h3⟩ := claim (2 ^ n) le_rfl
  exact ⟨h1, h3⟩
theorem silin_pr_val (D : MD T 𝓕 Q) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ T) :
    ((D.pr s : Set.Icc (0 : ℝ) T) : ℝ) = s := by
  unfold pr; rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]
theorem silin_inner_ge (D : MD T 𝓕 Q) (n : ℕ) (ζ : ℕ → Ω → ℝ) (ω : Ω) :
    ∑ k ∈ Finset.range (2 ^ n), ENNReal.ofReal (T / 2 ^ n) * ‖ζ k ω‖ₑ ^ 2 ≤
      ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖D.simpleEval n ζ (D.pr s) ω‖ₑ ^ 2 := by
  have hT := D.hT
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  set f : ℕ → ℝ := fun k => (k : ℝ) * T / 2 ^ n with hf
  have hfm : Monotone f := fun i j hij => by
    simp only [hf]; gcongr
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ n)) : Set ℕ)
      (fun k => Set.Ioc (f k) (f (k + 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := hfm (show i + 1 ≤ j by omega); linarith [hx.2, hy.1]
    · have := hfm (show j + 1 ≤ i by omega); linarith [hx.1, hy.2]
  have hsub : (⋃ k ∈ Finset.range (2 ^ n), Set.Ioc (f k) (f (k + 1))) ⊆ Set.Ioc 0 T := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range] at hx
    obtain ⟨k, hk, hx1, hx2⟩ := hx
    have h0 : 0 ≤ f k := by simp only [hf]; positivity
    have hT' : f (k + 1) ≤ T := by
      simp only [hf]; rw [div_le_iff₀ h2]
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
      nlinarith
    exact ⟨by linarith, by linarith⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [lintegral_biUnion_finset hdisj (fun k _ => measurableSet_Ioc)]
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_range] at hk
  have hcell : Set.EqOn (fun s => ‖D.simpleEval n ζ (D.pr s) ω‖ₑ ^ 2) (fun _ => ‖ζ k ω‖ₑ ^ 2)
      (Set.Ioc (f k) (f (k + 1))) := by
    intro x hx
    have h0 : 0 ≤ f k := by simp only [hf]; positivity
    have hT' : f (k + 1) ≤ T := by
      simp only [hf]; rw [div_le_iff₀ h2]
      have : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
      nlinarith
    have hxv := silin_pr_val D x (by linarith [hx.1]) (by linarith [hx.2])
    simp only
    rw [silin_simpleEval_cell D n ζ k hk (D.pr x) (by rw [hxv]; exact hx.1)
      (by rw [hxv]; have := hx.2; simp only [hf] at this; push_cast at this; exact this)]
  rw [setLIntegral_congr_fun measurableSet_Ioc hcell, setLIntegral_const, Real.volume_Ioc,
    mul_comm]
  apply le_of_eq
  congr 2
  simp only [hf]; push_cast; ring
theorem silin_iso [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (n : ℕ) (ζ : ℕ → Ω → ℝ)
    (hζ : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ζ k)) (C : ℝ) (hC : ∀ k ω, |ζ k ω| ≤ C)
    (t : Set.Icc (0 : ℝ) T) :
    ∫⁻ ω, ‖D.elemInt n ζ t ω‖ₑ ^ 2 ∂Q ≤
      ENNReal.ofReal D.S * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval n ζ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := by
  haveI := nonempty_of_isProbabilityMeasure Q
  have hS : 0 ≤ D.S := (D.a_nonneg D.t0 (Classical.arbitrary _)).trans (D.a_le _ _)
  have hT := D.hT
  obtain ⟨hL, hI⟩ := silin_iso_real D n ζ hζ C hC t
  have hζL : ∀ k, MemLp (ζ k) 2 Q := fun k =>
    memLp_of_bounded (a := -C) (b := C) (Filter.Eventually.of_forall fun ω => abs_le.mp (hC k ω))
      ((hζ k).mono (𝓕.le _)).aestronglyMeasurable 2
  have e1 : ∫⁻ ω, ‖D.elemInt n ζ t ω‖ₑ ^ 2 ∂Q = ENNReal.ofReal (∫ ω, D.elemInt n ζ t ω ^ 2 ∂Q) := by
    rw [ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [silin_enorm_sq]
  have e2 : ∀ k, ENNReal.ofReal (∫ ω, ζ k ω ^ 2 ∂Q) = ∫⁻ ω, ‖ζ k ω‖ₑ ^ 2 ∂Q := fun k => by
    rw [ofReal_integral_eq_lintegral_ofReal (hζL k).integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    simp_rw [silin_enorm_sq]
  rw [e1]
  calc ENNReal.ofReal (∫ ω, D.elemInt n ζ t ω ^ 2 ∂Q)
      ≤ ENNReal.ofReal (∑ k ∈ Finset.range (2 ^ n), D.S * (T / 2 ^ n) * ∫ ω, ζ k ω ^ 2 ∂Q) :=
        ENNReal.ofReal_le_ofReal hI
    _ = ENNReal.ofReal D.S * ∑ k ∈ Finset.range (2 ^ n),
          ENNReal.ofReal (T / 2 ^ n) * ∫⁻ ω, ‖ζ k ω‖ₑ ^ 2 ∂Q := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (by positivity)
          (integral_nonneg fun _ => sq_nonneg _)), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [← e2, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS, mul_assoc]
    _ = ENNReal.ofReal D.S * ∫⁻ ω, ∑ k ∈ Finset.range (2 ^ n),
          ENNReal.ofReal (T / 2 ^ n) * ‖ζ k ω‖ₑ ^ 2 ∂Q := by
        congr 1
        rw [lintegral_finset_sum]
        · apply Finset.sum_congr rfl; intro k _
          rw [lintegral_const_mul]
          exact (((hζ k).mono (𝓕.le _)).measurable.enorm.pow_const 2)
        · intro k _
          exact (((hζ k).mono (𝓕.le _)).measurable.enorm.pow_const 2).const_mul _
    _ ≤ _ := by
        gcongr with ω
        exact silin_inner_ge D n ζ ω
theorem silin_eLpNorm_sq {m : MeasurableSpace Ω} (μ : Measure Ω) (f : Ω → ℝ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
theorem silin_lt_of_sq_lt {a b : ℝ≥0∞} (h : a ^ 2 < b ^ 2) : a < b :=
  (ENNReal.pow_lt_pow_left_iff two_ne_zero).mp h
theorem silin_complete [IsProbabilityMeasure Q] (t : Set.Icc (0 : ℝ) T) (e : ℕ → Ω → ℝ)
    (he : ∀ m, StronglyMeasurable[𝓕 t] (e m)) (hfin : ∀ m, ∫⁻ ω, ‖e m ω‖ₑ ^ 2 ∂Q < ⊤)
    (Cc : ℝ≥0∞) (hCc : Cc ≠ ⊤)
    (hcau : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      ∫⁻ ω, ‖e n ω - e m ω‖ₑ ^ 2 ∂Q ≤ (Cc * 2⁻¹ ^ N) ^ 2) :
    ∃ g : Ω → ℝ, StronglyMeasurable[𝓕 t] g ∧
      Tendsto (fun m => ∫⁻ ω, ‖e m ω - g ω‖ₑ ^ 2 ∂Q) atTop (𝓝 0) := by
  have hle := 𝓕.le t
  have htr : ∀ f : Ω → ℝ, StronglyMeasurable[𝓕 t] f →
      eLpNorm f 2 (Q.trim hle) ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂Q := by
    intro f hf
    rw [eLpNorm_trim hle hf, silin_eLpNorm_sq]
  have hmem : ∀ m, MemLp (e m) 2 (Q.trim hle) := by
    intro m
    refine ⟨(he m).aestronglyMeasurable, ?_⟩
    have := htr (e m) (he m)
    by_contra hh
    rw [not_lt, top_le_iff] at hh
    rw [hh] at this
    simp at this
    exact absurd this.symm (hfin m).ne
  set B : ℕ → ℝ≥0∞ := fun N => (Cc + 1) * 2⁻¹ ^ N with hB
  have hBsum : ∑' i, B i ≠ ⊤ := by
    simp only [hB]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.mul_ne_top (by simpa using hCc) (by simp)
  have hcau' : ∀ N n m : ℕ, N ≤ n → N ≤ m →
      eLpNorm (e n - e m) 2 (Q.trim hle) < B N := by
    intro N n m hn hm
    apply silin_lt_of_sq_lt
    rw [htr _ ((he n).sub (he m))]
    refine lt_of_le_of_lt (hcau N n m hn hm) ?_
    apply (ENNReal.pow_lt_pow_left_iff two_ne_zero).mpr
    simp only [hB]
    have h1 : (2⁻¹ : ℝ≥0∞) ^ N ≠ 0 := by simp
    have h2 : (2⁻¹ : ℝ≥0∞) ^ N ≠ ⊤ := by simp
    rw [mul_comm Cc, mul_comm (Cc + 1)]
    exact ENNReal.mul_lt_mul_right h1 h2 (ENNReal.lt_add_right hCc one_ne_zero)
  obtain ⟨fl, hfl, hlim⟩ := Lp.cauchy_complete_eLpNorm (μ := Q.trim hle) (le_of_eq rfl |>.trans
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)) hmem hBsum hcau'
  refine ⟨hfl.1.mk fl, hfl.1.stronglyMeasurable_mk, ?_⟩
  have hc : Tendsto (fun m => eLpNorm (e m - hfl.1.mk fl) 2 (Q.trim hle) ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun m => eLpNorm (e m - fl) 2 (Q.trim hle) ^ 2) atTop (𝓝 (0 ^ 2)) :=
      (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hlim
    rw [zero_pow two_ne_zero] at this
    refine this.congr fun m => ?_
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [hfl.1.ae_eq_mk] with ω hω
    simp [hω]
  refine hc.congr fun m => ?_
  rw [htr _ ((he m).sub hfl.1.stronglyMeasurable_mk)]
  rfl
theorem silin_elemInt_sm (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, StronglyMeasurable[𝓕 (D.grid n k)] (ξ k)) (t : Set.Icc (0 : ℝ) T) :
    StronglyMeasurable[𝓕 t] (D.elemInt n ξ t) := by
  unfold elemInt
  refine Finset.stronglyMeasurable_fun_sum _ (fun k _ => ?_)
  by_cases h : D.grid n k ≤ t
  · exact ((hξ k).mono (𝓕.mono h)).mul (((D.mart.1 _).mono (𝓕.mono (min_le_right _ _))).sub
      ((D.mart.1 _).mono (𝓕.mono (min_le_right _ _))))
  · push Not at h
    have h1 : min (D.grid n (k + 1)) t = t :=
      min_eq_right (h.le.trans (silin_grid_mono D n (Nat.le_succ k)))
    have h2 : min (D.grid n k) t = t := min_eq_right h.le
    have : (fun ω => ξ k ω * (D.M (min (D.grid n (k + 1)) t) ω - D.M (min (D.grid n k) t) ω))
        = fun _ => 0 := by
      funext ω; rw [h1, h2]; ring
    rw [this]; exact stronglyMeasurable_const
theorem silin_int_sm {α : Type*} {m : MeasurableSpace α} (F : α × ℝ → ℝ)
    (hF : StronglyMeasurable F) (a b : ℝ) :
    StronglyMeasurable (fun x => ∫ y in a..b, F (x, y)) := by
  have h1 := hF.integral_prod_right' (ν := volume.restrict (Set.Ioc a b))
  have h2 := hF.integral_prod_right' (ν := volume.restrict (Set.Ioc b a))
  exact h1.sub h2
noncomputable def silin_lag (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ) (n k : ℕ)
    (ω : Ω) : ℝ :=
  if k = 0 ∨ 2 ^ n < k then 0
  else (2 ^ n / T) * ∫ y in ((k : ℝ) - 1) * T / 2 ^ n..(k : ℝ) * T / 2 ^ n, φ (D.pr y) ω
theorem silin_lag_sm (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (n k : ℕ) :
    StronglyMeasurable[𝓕 (D.grid n k)] (silin_lag D φ n k) := by
  unfold silin_lag
  by_cases hk : k = 0 ∨ 2 ^ n < k
  · simp only [hk, if_true]; exact stronglyMeasurable_const
  · simp only [hk, if_false]
    push Not at hk
    set i := D.grid n k
    have hi : (i : ℝ) = k * T / 2 ^ n := silin_grid_val D n k hk.2
    have heq : (fun ω => ∫ y in ((k : ℝ) - 1) * T / 2 ^ n..(k : ℝ) * T / 2 ^ n, φ (D.pr y) ω)
        = fun ω => ∫ y in ((k : ℝ) - 1) * T / 2 ^ n..(k : ℝ) * T / 2 ^ n,
            φ (D.pr (min y (i : ℝ))) ω := by
      funext ω
      apply intervalIntegral.integral_congr
      intro y hy
      have hT := D.hT
      have hab : ((k : ℝ) - 1) * T / 2 ^ n ≤ (k : ℝ) * T / 2 ^ n := by
        gcongr; linarith
      rw [Set.uIcc_of_le hab] at hy
      simp only
      rw [min_eq_left (hi ▸ hy.2)]
    have h := silin_int_sm (m := 𝓕 i) _ (silin_prog_joint D hφ i)
      (((k : ℝ) - 1) * T / 2 ^ n) ((k : ℝ) * T / 2 ^ n)
    rw [← heq] at h
    exact h.const_mul _
theorem silin_lag_bound (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ) (B : ℝ)
    (hB : ∀ s ω, |φ s ω| ≤ B) (n k : ℕ) (ω : Ω) : |silin_lag D φ n k ω| ≤ B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB D.t0 ω)
  unfold silin_lag
  split_ifs
  · simpa using hB0
  · have hT := D.hT
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := ((k : ℝ) - 1) * T / 2 ^ n)
      (b := (k : ℝ) * T / 2 ^ n) (C := B) (f := fun y => φ (D.pr y) ω)
      (fun y _ => by rw [Real.norm_eq_abs]; exact hB _ _)
    rw [Real.norm_eq_abs] at this
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 ^ n / T)]
    have hd : |(k : ℝ) * T / 2 ^ n - ((k : ℝ) - 1) * T / 2 ^ n| = T / 2 ^ n := by
      rw [abs_of_nonneg] <;> [ring; (field_simp; linarith)]
    rw [hd] at this
    calc 2 ^ n / T * |∫ y in ((k : ℝ) - 1) * T / 2 ^ n..(k : ℝ) * T / 2 ^ n, φ (D.pr y) ω|
        ≤ 2 ^ n / T * (B * (T / 2 ^ n)) := by gcongr
      _ = B := by field_simp
theorem silin_h_tendsto (hT : 0 < T) : Tendsto (fun n : ℕ => T / 2 ^ n) atTop (𝓝 0) := by
  have : Tendsto (fun n : ℕ => T * (1 / 2) ^ n) atTop (𝓝 (T * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul T
  rw [mul_zero] at this
  refine this.congr fun n => ?_
  rw [one_div, inv_pow]; ring
theorem silin_lag_tendsto (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (ω : Ω) :
    ∀ᵐ x ∂(volume : Measure ℝ), 0 < x → x ≤ T →
      Tendsto (fun n => D.simpleEval n (silin_lag D φ n) (D.pr x) ω) atTop
        (𝓝 (φ (D.pr x) ω)) := by
  have hT := D.hT
  set f : ℝ → ℝ := fun y => φ (D.pr y) ω with hf
  have hfm : Measurable f := silin_section_meas D hφ ω
  have hloc : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    apply Measure.integrableOn_of_bounded (M := B) hK.measure_lt_top.ne hfm.aestronglyMeasurable
    filter_upwards with y
    rw [Real.norm_eq_abs]; exact hB _ _
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hloc 3] with x hx hx0 hxT
  have hcell := fun n : ℕ => silin_cell_exists hT n x hx0 hxT
  set kk : ℕ → ℕ := fun n => Classical.choose (hcell n) with hkk
  have hkks := fun n : ℕ => Classical.choose_spec (hcell n)
  set h : ℕ → ℝ := fun n => T / 2 ^ n with hh
  have hpos : ∀ n, 0 < h n := fun n => by simp only [hh]; positivity
  set w : ℕ → ℝ := fun n => ((kk n : ℝ) - 1 / 2) * h n with hw
  set δ : ℕ → ℝ := fun n => h n / 2 with hδ
  have hδlim : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
    · have := (silin_h_tendsto hT).div_const 2
      rw [zero_div] at this; exact this
    · simp only [hδ, Set.mem_Ioi]; linarith [hpos n]
  have hxmem : ∀ᶠ n in atTop, x ∈ Metric.closedBall (w n) (3 * δ n) := by
    refine Filter.Eventually.of_forall fun n => ?_
    obtain ⟨_, h1, h2⟩ := hkks n
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have e1 : (kk n : ℝ) * T / 2 ^ n = (kk n : ℝ) * h n := by simp only [hh]; ring
    have e2 : ((kk n : ℝ) + 1) * T / 2 ^ n = ((kk n : ℝ) + 1) * h n := by simp only [hh]; ring
    rw [e1] at h1; rw [e2] at h2
    simp only [hw, hδ]
    constructor <;> nlinarith [hpos n]
  have H := hx w δ hδlim hxmem
  apply H.congr'
  have hev : ∀ᶠ n in atTop, h n < x :=
    (silin_h_tendsto hT).eventually (gt_mem_nhds hx0)
  filter_upwards [hev] with n hn
  obtain ⟨hk, h1, h2⟩ := hkks n
  have hk0 : kk n ≠ 0 := by
    intro h0
    have h2' : x ≤ ((kk n : ℝ) + 1) * T / 2 ^ n := h2
    rw [h0] at h2'
    have h2 := h2'
    simp only [Nat.cast_zero, zero_add, one_mul] at h2
    exact absurd h2 (not_le.mpr hn)
  have hxv := silin_pr_val D x hx0.le hxT
  rw [silin_simpleEval_cell D n _ (kk n) hk (D.pr x) (by rw [hxv]; exact h1)
    (by rw [hxv]; exact h2)]
  unfold silin_lag
  rw [if_neg (by push Not; exact ⟨hk0, hk.le⟩)]
  have hle : w n - δ n ≤ w n + δ n := by simp only [hδ]; linarith [hpos n]
  rw [setAverage_eq, Real.closedBall_eq_Icc, Real.volume_real_Icc_of_le hle,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have ea : w n - δ n = ((kk n : ℝ) - 1) * T / 2 ^ n := by simp only [hw, hδ, hh]; ring
  have eb : w n + δ n = (kk n : ℝ) * T / 2 ^ n := by simp only [hw, hδ, hh]; ring
  have ec : (kk n : ℝ) * T / 2 ^ n - ((kk n : ℝ) - 1) * T / 2 ^ n = T / 2 ^ n := by ring
  rw [ea, eb, ec, smul_eq_mul]
  congr 1
  field_simp
theorem silin_simpleEval_bound (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ k ω, |ξ k ω| ≤ B) (s : Set.Icc (0 : ℝ) T) (ω : Ω) :
    |D.simpleEval n ξ s ω| ≤ B := by
  by_cases hs : (s : ℝ) ≤ 0
  · rw [silin_simpleEval_zero D n ξ s hs]; simpa using hB0
  · push Not at hs
    obtain ⟨k, hk, h1, h2⟩ := silin_cell_exists D.hT n s hs s.2.2
    rw [silin_simpleEval_cell D n ξ k hk s h1 h2]; exact hB k ω
theorem silin_simpleEval_meas (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ)
    (hξ : ∀ k, Measurable (ξ k)) :
    Measurable (fun p : Ω × ℝ => D.simpleEval n ξ (D.pr p.2) p.1) := by
  unfold simpleEval
  refine Finset.measurable_fun_sum _ (fun k _ => ?_)
  have hpr : Measurable fun a : Ω × ℝ => D.pr a.2 :=
    (continuous_projIcc.measurable).comp measurable_snd
  refine Measurable.ite ?_ ((hξ k).comp measurable_fst) measurable_const
  have hpr' : Measurable fun a : Ω × ℝ => ((D.pr a.2 : Set.Icc (0:ℝ) T) : ℝ) :=
    measurable_subtype_coe.comp hpr
  exact (measurableSet_lt measurable_const hpr).inter (measurableSet_le hpr' measurable_const)
theorem silin_approx [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) :
    Tendsto (fun n => ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval n (silin_lag D φ n) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q)
      atTop (𝓝 0) := by
  have := nonempty_of_isProbabilityMeasure Q
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB D.t0 (Classical.arbitrary _))
  set G : ℕ → Ω × ℝ → ℝ≥0∞ := fun n p =>
    ‖D.simpleEval n (silin_lag D φ n) (D.pr p.2) p.1 - φ (D.pr p.2) p.1‖ₑ ^ 2 with hG
  have hGm : ∀ n, Measurable (G n) := by
    intro n
    have h1 := silin_simpleEval_meas D n (silin_lag D φ n)
      (fun k => ((silin_lag_sm D hφ n k).mono (𝓕.le _)).measurable)
    have h2 := (silin_prog_joint_T D hφ).measurable
    exact ((h1.sub h2).enorm).pow_const 2
  have hGb : ∀ n p, G n p ≤ ENNReal.ofReal ((2 * B) ^ 2) := by
    intro n p
    simp only [hG]
    rw [silin_enorm_sq]
    apply ENNReal.ofReal_le_ofReal
    have h1 := silin_simpleEval_bound D n (silin_lag D φ n) B hB0
      (silin_lag_bound D φ B hB n) (D.pr p.2) p.1
    have h2 := hB (D.pr p.2) p.1
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    calc |_| ≤ |D.simpleEval n (silin_lag D φ n) (D.pr p.2) p.1| + |φ (D.pr p.2) p.1| :=
          abs_sub _ _
      _ ≤ 2 * B := by linarith
  have inner : ∀ ω, Tendsto (fun n => ∫⁻ s in Set.Ioc (0 : ℝ) T, G n (ω, s) ∂volume)
      atTop (𝓝 0) := by
    intro ω
    have := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (Set.Ioc 0 T))
      (F := fun n s => G n (ω, s)) (f := fun _ => 0) (fun _ => ENNReal.ofReal ((2 * B) ^ 2))
      (fun n => (hGm n).comp measurable_prodMk_left)
      (fun n => Filter.Eventually.of_forall fun s => hGb n (ω, s))
      (by simp [lintegral_const, ENNReal.mul_ne_top])
      (by
        have h := silin_lag_tendsto D hφ B hB ω
        filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioc] with x hx hmem
        have hc := hx hmem.1 hmem.2
        have : Tendsto (fun n => D.simpleEval n (silin_lag D φ n) (D.pr x) ω - φ (D.pr x) ω)
            atTop (𝓝 0) := by
          have := hc.sub_const (φ (D.pr x) ω); rwa [sub_self] at this
        have h3 := ((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_enorm.tendsto _).comp this)
        have h4 : ‖(0:ℝ)‖ₑ ^ 2 = 0 := by simp
        rw [h4] at h3
        exact h3)
    simpa using this
  have := tendsto_lintegral_of_dominated_convergence (μ := Q)
    (F := fun n ω => ∫⁻ s in Set.Ioc (0 : ℝ) T, G n (ω, s) ∂volume) (f := fun _ => 0)
    (fun _ => ENNReal.ofReal ((2 * B) ^ 2) * volume (Set.Ioc (0 : ℝ) T))
    (fun n => (hGm n).lintegral_prod_right')
    (fun n => Filter.Eventually.of_forall fun ω => by
      calc ∫⁻ s in Set.Ioc (0 : ℝ) T, G n (ω, s) ∂volume
          ≤ ∫⁻ s in Set.Ioc (0 : ℝ) T, ENNReal.ofReal ((2 * B) ^ 2) ∂volume :=
            lintegral_mono fun s => hGb n (ω, s)
        _ = _ := by rw [setLIntegral_const])
    (by simp [lintegral_const, ENNReal.mul_ne_top])
    (Filter.Eventually.of_forall inner)
  simpa using this
theorem silin_combine (D : MD T 𝓕 Q) (n1 n2 : ℕ) (ξ1 ξ2 : ℕ → Ω → ℝ) (c1 c2 : ℝ)
    (h1 : ∀ k, StronglyMeasurable[𝓕 (D.grid n1 k)] (ξ1 k))
    (h2 : ∀ k, StronglyMeasurable[𝓕 (D.grid n2 k)] (ξ2 k))
    (B1 B2 : ℝ) (hB1 : ∀ k ω, |ξ1 k ω| ≤ B1) (hB2 : ∀ k ω, |ξ2 k ω| ≤ B2) :
    ∃ (L : ℕ) (ζ : ℕ → Ω → ℝ), (∀ k, StronglyMeasurable[𝓕 (D.grid L k)] (ζ k)) ∧
      (∀ k ω, |ζ k ω| ≤ |c1| * B1 + |c2| * B2) ∧
      (∀ t ω, D.elemInt L ζ t ω = c1 * D.elemInt n1 ξ1 t ω + c2 * D.elemInt n2 ξ2 t ω) ∧
      (∀ s ω, D.simpleEval L ζ s ω = c1 * D.simpleEval n1 ξ1 s ω + c2 * D.simpleEval n2 ξ2 s ω) := by
  set L := max n1 n2
  have e1 : n1 + (L - n1) = L := Nat.add_sub_cancel' (le_max_left _ _)
  have e2 : n2 + (L - n2) = L := Nat.add_sub_cancel' (le_max_right _ _)
  refine ⟨L, fun k ω => c1 * ξ1 (k / 2 ^ (L - n1)) ω + c2 * ξ2 (k / 2 ^ (L - n2)) ω,
    ?_, ?_, ?_, ?_⟩
  · intro k
    have g1 := silin_grid_div_le D n1 (L - n1) k
    have g2 := silin_grid_div_le D n2 (L - n2) k
    rw [e1] at g1; rw [e2] at g2
    exact (((h1 _).mono (𝓕.mono g1)).const_mul c1).add (((h2 _).mono (𝓕.mono g2)).const_mul c2)
  · intro k ω
    calc |c1 * ξ1 (k / 2 ^ (L - n1)) ω + c2 * ξ2 (k / 2 ^ (L - n2)) ω|
        ≤ |c1 * ξ1 (k / 2 ^ (L - n1)) ω| + |c2 * ξ2 (k / 2 ^ (L - n2)) ω| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_mul]
        gcongr
        · exact hB1 _ _
        · exact hB2 _ _
  · intro t ω
    rw [silin_elemInt_add, silin_elemInt_smul, silin_elemInt_smul]
    have r1 := silin_elemInt_refine D n1 (L - n1) ξ1
    have r2 := silin_elemInt_refine D n2 (L - n2) ξ2
    rw [e1] at r1; rw [e2] at r2
    rw [r1, r2]
  · intro t ω
    rw [silin_simpleEval_add, silin_simpleEval_smul, silin_simpleEval_smul]
    have r1 := silin_simpleEval_refine D n1 (L - n1) ξ1
    have r2 := silin_simpleEval_refine D n2 (L - n2) ξ2
    rw [e1] at r1; rw [e2] at r2
    rw [r1, r2]
theorem silin_err_meas (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (n : ℕ) (ξ : ℕ → Ω → ℝ) (hξ : ∀ k, Measurable (ξ k)) :
    Measurable (fun p : Ω × ℝ => ‖D.simpleEval n ξ (D.pr p.2) p.1 - φ (D.pr p.2) p.1‖ₑ ^ 2) :=
  (((silin_simpleEval_meas D n ξ hξ).sub (silin_prog_joint_T D hφ).measurable).enorm).pow_const 2
theorem silin_dist_le_inner (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (n1 n2 : ℕ) (ξ1 ξ2 : ℕ → Ω → ℝ)
    (h1 : ∀ k, Measurable (ξ1 k)) (h2 : ∀ k, Measurable (ξ2 k)) (F : Set.Icc (0:ℝ) T → Ω → ℝ)
    (hF : ∀ s ω, F s ω = D.simpleEval n1 ξ1 s ω - D.simpleEval n2 ξ2 s ω) (ω : Ω) :
    ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖F (D.pr s) ω‖ₑ ^ 2 ≤
      2 * (∫⁻ s in Set.Ioc (0 : ℝ) T, ‖D.simpleEval n1 ξ1 (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2) +
        2 * (∫⁻ s in Set.Ioc (0 : ℝ) T, ‖D.simpleEval n2 ξ2 (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2) := by
  have hm1 : Measurable (fun s : ℝ => ‖D.simpleEval n1 ξ1 (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2) :=
    by
      have h := (silin_err_meas D hφ n1 ξ1 h1).comp (measurable_prodMk_left (x := ω))
      exact h
  have hm2 : Measurable (fun s : ℝ => ‖D.simpleEval n2 ξ2 (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2) :=
    by
      have h := (silin_err_meas D hφ n2 ξ2 h2).comp (measurable_prodMk_left (x := ω))
      exact h
  rw [← lintegral_const_mul 2 hm1, ← lintegral_const_mul 2 hm2,
    ← lintegral_add_left (hm1.const_mul 2)]
  apply lintegral_mono
  intro s
  simp only [hF]
  have := silin_enorm_add_sq (D.simpleEval n1 ξ1 (D.pr s) ω - φ (D.pr s) ω)
    (-(D.simpleEval n2 ξ2 (D.pr s) ω - φ (D.pr s) ω))
  rw [enorm_neg] at this
  convert this using 2
  ring
theorem silin_err_int_meas (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (n : ℕ) (ξ : ℕ → Ω → ℝ) (hξ : ∀ k, Measurable (ξ k)) :
    Measurable (fun ω => ∫⁻ s in Set.Ioc (0 : ℝ) T,
      ‖D.simpleEval n ξ (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2) :=
  (silin_err_meas D hφ n ξ hξ).lintegral_prod_right'
theorem silin_dist_le (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (n1 n2 : ℕ) (ξ1 ξ2 : ℕ → Ω → ℝ)
    (h1 : ∀ k, Measurable (ξ1 k)) (h2 : ∀ k, Measurable (ξ2 k)) (F : Set.Icc (0:ℝ) T → Ω → ℝ)
    (hF : ∀ s ω, F s ω = D.simpleEval n1 ξ1 s ω - D.simpleEval n2 ξ2 s ω) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ‖F (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q ≤
      2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval n1 ξ1 (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q +
        2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval n2 ξ2 (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := by
  have M1 := silin_err_int_meas D hφ n1 ξ1 h1
  have M2 := silin_err_int_meas D hφ n2 ξ2 h2
  rw [← lintegral_const_mul 2 M1, ← lintegral_const_mul 2 M2,
    ← lintegral_add_left (M1.const_mul 2)]
  exact lintegral_mono fun ω => silin_dist_le_inner D hφ n1 n2 ξ1 ξ2 h1 h2 F hF ω
theorem silin_geo_pos (m : ℕ) : (0 : ℝ≥0∞) < ((2⁻¹ : ℝ≥0∞) ^ m) ^ 2 :=
  ENNReal.pow_pos (ENNReal.pow_pos (by norm_num) _) _
theorem silin_geo_tendsto : Tendsto (fun m : ℕ => ((2⁻¹ : ℝ≥0∞) ^ m) ^ 2) atTop (𝓝 0) := by
  have h : (fun m : ℕ => ((2⁻¹ : ℝ≥0∞) ^ m) ^ 2) = fun m => ((2⁻¹ : ℝ≥0∞) ^ 2) ^ m := by
    funext m; rw [← pow_mul, ← pow_mul, mul_comm]
  rw [h]
  apply ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
  have : (2⁻¹ : ℝ≥0∞) ^ 2 ≤ 2⁻¹ := pow_le_of_le_one (by norm_num) (by norm_num) (by norm_num)
  exact this.trans_lt (by norm_num)
theorem silin_geo_anti {N n : ℕ} (h : N ≤ n) :
    ((2⁻¹ : ℝ≥0∞) ^ n) ^ 2 ≤ ((2⁻¹ : ℝ≥0∞) ^ N) ^ 2 := by
  exact pow_le_pow_left₀ zero_le (pow_right_anti₀ zero_le (by norm_num) h) 2
theorem silin_mk [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (nn : ℕ → ℕ) (ξ : ℕ → ℕ → Ω → ℝ)
    (hξ : ∀ m k, StronglyMeasurable[𝓕 (D.grid (nn m) k)] (ξ m k))
    (hB : ∀ m, ∃ B, ∀ k ω, |ξ m k ω| ≤ B)
    (herr : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval (nn m) (ξ m) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q ≤
        ((2⁻¹ : ℝ≥0∞) ^ m) ^ 2) :
    ∃ I, D.IsSI φ I := by
  have := nonempty_of_isProbabilityMeasure Q
  have hS : 0 ≤ D.S := (D.a_nonneg D.t0 (Classical.arbitrary _)).trans (D.a_le _ _)
  have hξm : ∀ m k, Measurable (ξ m k) := fun m k => ((hξ m k).mono (𝓕.le _)).measurable
  set Cc : ℝ≥0∞ := 2 * ENNReal.ofReal (Real.sqrt D.S) with hCc
  have hCcT : Cc ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  have hcau : ∀ t : Set.Icc (0 : ℝ) T, ∀ N n m : ℕ, N ≤ n → N ≤ m →
      ∫⁻ ω, ‖D.elemInt (nn n) (ξ n) t ω - D.elemInt (nn m) (ξ m) t ω‖ₑ ^ 2 ∂Q ≤
        (Cc * 2⁻¹ ^ N) ^ 2 := by
    intro t N n m hn hm
    obtain ⟨B1, hB1⟩ := hB n
    obtain ⟨B2, hB2⟩ := hB m
    obtain ⟨L, ζ, hζ, hζB, hel, hse⟩ := silin_combine D (nn n) (nn m) (ξ n) (ξ m) 1 (-1)
      (hξ n) (hξ m) B1 B2 hB1 hB2
    calc ∫⁻ ω, ‖D.elemInt (nn n) (ξ n) t ω - D.elemInt (nn m) (ξ m) t ω‖ₑ ^ 2 ∂Q
        = ∫⁻ ω, ‖D.elemInt L ζ t ω‖ₑ ^ 2 ∂Q := by
          congr 1; funext ω; rw [hel]; ring_nf
      _ ≤ ENNReal.ofReal D.S * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval L ζ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := silin_iso D L ζ hζ _ hζB t
      _ ≤ ENNReal.ofReal D.S * (2 * ((2⁻¹ : ℝ≥0∞) ^ N) ^ 2 + 2 * ((2⁻¹ : ℝ≥0∞) ^ N) ^ 2) := by
          gcongr
          refine (silin_dist_le D hφ (nn n) (nn m) (ξ n) (ξ m) (hξm n) (hξm m)
            (D.simpleEval L ζ) (fun s ω => by rw [hse]; ring)).trans ?_
          gcongr
          · exact (herr n).trans (silin_geo_anti hn)
          · exact (herr m).trans (silin_geo_anti hm)
      _ = (Cc * 2⁻¹ ^ N) ^ 2 := by
          rw [hCc, mul_pow, mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            Real.sq_sqrt hS]
          ring
  have hfin : ∀ t : Set.Icc (0 : ℝ) T, ∀ m,
      ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) t ω‖ₑ ^ 2 ∂Q < ⊤ := by
    intro t m
    obtain ⟨B1, hB1⟩ := hB m
    have h := (silin_iso_real D (nn m) (ξ m) (hξ m) B1 hB1 t).1.eLpNorm_lt_top
    rw [← silin_eLpNorm_sq]
    exact ENNReal.pow_lt_top h
  have hex := fun t : Set.Icc (0 : ℝ) T => silin_complete t
    (fun m => D.elemInt (nn m) (ξ m) t) (fun m => silin_elemInt_sm D (nn m) (ξ m) (hξ m) t)
    (hfin t) Cc hCcT (hcau t)
  refine ⟨fun t => Classical.choose (hex t), fun t => (Classical.choose_spec (hex t)).1,
    nn, ξ, hξ, hB, ?_, fun t => (Classical.choose_spec (hex t)).2⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds silin_geo_tendsto
    (fun m => zero_le) herr
theorem silin_t0_le (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) : D.t0 ≤ t := by
  change (0 : ℝ) ≤ t; exact t.2.1
theorem silin_le_tT (D : MD T 𝓕 Q) (t : Set.Icc (0 : ℝ) T) : t ≤ D.tT := by
  change (t : ℝ) ≤ T; exact t.2.2
theorem silin_elemInt_t0 (D : MD T 𝓕 Q) (n : ℕ) (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    D.elemInt n ξ D.t0 ω = 0 := by
  unfold elemInt
  apply Finset.sum_eq_zero
  intro k _
  rw [min_eq_right (silin_t0_le D _), min_eq_right (silin_t0_le D _)]
  ring
theorem silin_enorm_mul_sq (c x : ℝ) : ‖c * x‖ₑ ^ 2 = ‖c‖ₑ ^ 2 * ‖x‖ₑ ^ 2 := by
  rw [enorm_mul, mul_pow]
theorem silin_ae_zero_of_lintegral {m0 : MeasurableSpace Ω} {μ : Measure Ω} {f : Ω → ℝ}
    (hf : Measurable f) (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ = 0) : f =ᵐ[μ] 0 := by
  have := (lintegral_eq_zero_iff (hf.enorm.pow_const 2)).1 h
  filter_upwards [this] with ω hω
  simpa using hω
theorem exists_SI [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ)
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) :
    ∃ I, D.IsSI φ I := by
  have hA := silin_approx D hφ B hB
  have hex : ∀ m : ℕ, ∃ n, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
      ‖D.simpleEval n (silin_lag D φ n) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q ≤
        ((2⁻¹ : ℝ≥0∞) ^ m) ^ 2 := fun m =>
    ((hA.eventually (gt_mem_nhds (silin_geo_pos m))).exists).imp fun _ h => h.le
  choose nn hnn using hex
  exact silin_mk D hφ nn (fun m => silin_lag D φ (nn m)) (fun m k => silin_lag_sm D hφ (nn m) k)
    (fun m => ⟨B, fun k ω => silin_lag_bound D φ B hB (nn m) k ω⟩) hnn
theorem SI_zero [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hI : D.IsSI φ I) : I D.t0 =ᵐ[Q] 0 := by
  obtain ⟨hm, nn, ξ, -, -, -, hconv⟩ := hI
  have h := hconv D.t0
  simp only [silin_elemInt_t0, zero_sub, enorm_neg] at h
  exact silin_ae_zero_of_lintegral ((hm D.t0).mono (𝓕.le _)).measurable
    (tendsto_nhds_unique tendsto_const_nhds h)
theorem silin_add_le (a b c d : ℝ) : ‖(a + b) - (c + d)‖ₑ ^ 2 ≤ 2 * ‖a - c‖ₑ ^ 2 + 2 * ‖b - d‖ₑ ^ 2 := by
  have := silin_enorm_add_sq (a - c) (b - d)
  convert this using 3; ring
theorem silin_SI_add_of_meas [IsProbabilityMeasure Q] (D : MD T 𝓕 Q)
    {φ ψ I J : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hψ : Measurable (fun p : Ω × ℝ => ψ (D.pr p.2) p.1))
    (hI : D.IsSI φ I) (hJ : D.IsSI ψ J) :
    D.IsSI (fun s ω => φ s ω + ψ s ω) (fun t ω => I t ω + J t ω) := by
  obtain ⟨hm1, nn1, ξ1, hξ1, hB1, herr1, hconv1⟩ := hI
  obtain ⟨hm2, nn2, ξ2, hξ2, hB2, herr2, hconv2⟩ := hJ
  choose B1 hB1 using hB1
  choose B2 hB2 using hB2
  choose L ζ hζ hζB hel hse using fun m => silin_combine D (nn1 m) (nn2 m) (ξ1 m) (ξ2 m) 1 1
    (hξ1 m) (hξ2 m) (B1 m) (B2 m) (hB1 m) (hB2 m)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine ⟨fun t => (hm1 t).add (hm2 t), L, ζ, hζ, fun m => ⟨_, hζB m⟩, ?_, fun t => ?_⟩
  · have hg : ∀ m, Measurable (fun p : Ω × ℝ =>
        ‖D.simpleEval (nn2 m) (ξ2 m) (D.pr p.2) p.1 - ψ (D.pr p.2) p.1‖ₑ ^ 2) := fun m =>
      ((silin_simpleEval_meas D _ _ (fun k => ((hξ2 m k).mono (𝓕.le _)).measurable)).sub
        hψ).enorm.pow_const 2
    have hle : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval (L m) (ζ m) (D.pr s) ω - (φ (D.pr s) ω + ψ (D.pr s) ω)‖ₑ ^ 2 ∂volume ∂Q ≤
        2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn1 m) (ξ1 m) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q +
        2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn2 m) (ξ2 m) (D.pr s) ω - ψ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := by
      intro m
      have hgm : Measurable (fun ω => 2 * ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn2 m) (ξ2 m) (D.pr s) ω - ψ (D.pr s) ω‖ₑ ^ 2) :=
        ((hg m).lintegral_prod_right').const_mul 2
      rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul 2 (hg m).lintegral_prod_right',
        ← lintegral_add_right _ hgm]
      refine lintegral_mono fun ω => ?_
      have hgs : Measurable (fun s : ℝ => 2 *
          ‖D.simpleEval (nn2 m) (ξ2 m) (D.pr s) ω - ψ (D.pr s) ω‖ₑ ^ 2) := by
        have h := (hg m).comp (measurable_prodMk_left (x := ω))
        exact h.const_mul 2
      rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
        ← lintegral_add_right _ hgs]
      refine lintegral_mono fun s => ?_
      simp only [hse, one_mul]
      exact silin_add_le _ _ _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => zero_le) hle
    have := (ENNReal.Tendsto.const_mul herr1 (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul herr2 (Or.inr h2))
    simpa using this
  · have hle : ∀ m, ∫⁻ ω, ‖D.elemInt (L m) (ζ m) t ω - (I t ω + J t ω)‖ₑ ^ 2 ∂Q ≤
        2 * ∫⁻ ω, ‖D.elemInt (nn1 m) (ξ1 m) t ω - I t ω‖ₑ ^ 2 ∂Q +
        2 * ∫⁻ ω, ‖D.elemInt (nn2 m) (ξ2 m) t ω - J t ω‖ₑ ^ 2 ∂Q := by
      intro m
      have hgm : Measurable (fun ω => 2 * ‖D.elemInt (nn2 m) (ξ2 m) t ω - J t ω‖ₑ ^ 2) :=
        ((((silin_elemInt_sm D _ _ (hξ2 m) t).sub (hm2 t)).mono (𝓕.le _)).measurable.enorm.pow_const
          2).const_mul 2
      rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
        ← lintegral_add_right _ hgm]
      refine lintegral_mono fun ω => ?_
      simp only [hel, one_mul]
      exact silin_add_le _ _ _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => zero_le) hle
    have := (ENNReal.Tendsto.const_mul (hconv1 t) (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul (hconv2 t) (Or.inr h2))
    simpa using this
theorem silin_cell_grid (D : MD T 𝓕 Q) (N : ℕ) (s : Set.Icc (0 : ℝ) T) (hs : 0 < (s : ℝ)) :
    ∃ k, k < 2 ^ N ∧ D.grid N k < s ∧ s ≤ D.grid N (k + 1) ∧
      ∀ (ξ : ℕ → Ω → ℝ) ω, D.simpleEval N ξ s ω = ξ k ω := by
  obtain ⟨k, hk, h1, h2⟩ := silin_cell_exists D.hT N s hs s.2.2
  refine ⟨k, hk, ?_, ?_, fun ξ ω => silin_simpleEval_cell D N ξ k hk s h1 h2 ω⟩
  · rw [← Subtype.coe_lt_coe, silin_grid_val D N k hk.le]; exact h1
  · rw [← Subtype.coe_le_coe, silin_grid_val D N (k + 1) hk]; push_cast; exact h2
theorem silin_cell_iff (D : MD T 𝓕 Q) (n p j k0 : ℕ) (s : Set.Icc (0 : ℝ) T)
    (h1 : D.grid (n + p) k0 < s) (h2 : s ≤ D.grid (n + p) (k0 + 1)) :
    k0 / 2 ^ p = j ↔ (D.grid n j < s ∧ s ≤ D.grid n (j + 1)) := by
  have hdm := Nat.div_add_mod k0 (2 ^ p)
  have hmod := Nat.mod_lt k0 (show 0 < 2 ^ p by positivity)
  set i := k0 / 2 ^ p with hi
  have hgi : D.grid n i < s := lt_of_le_of_lt (silin_grid_div_le D n p k0) h1
  have hgi1 : s ≤ D.grid n (i + 1) := by
    rw [← silin_grid_refine D n p (i + 1)]
    refine h2.trans (silin_grid_mono D _ ?_)
    rw [add_mul, one_mul, mul_comm]; linarith
  constructor
  · rintro rfl; exact ⟨hgi, hgi1⟩
  · rintro ⟨hj1, hj2⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact lt_irrefl _ ((hgi1.trans (silin_grid_mono D n h)).trans_lt hj1)
    · exact lt_irrefl _ (((silin_grid_mono D n h).trans_lt hgi).trans_le hj2)
theorem silin_local_simple (D : MD T 𝓕 Q) (n p j : ℕ) (ℓ : Ω → ℝ) (ξ' : ℕ → Ω → ℝ)
    (s : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.simpleEval (n + p) (fun k ω => if k / 2 ^ p = j then ℓ ω * ξ' k ω else 0) s ω =
      if D.grid n j < s ∧ s ≤ D.grid n (j + 1) then ℓ ω * D.simpleEval (n + p) ξ' s ω
      else 0 := by
  rcases (s.2.1).lt_or_eq with hs | hs
  · obtain ⟨k0, -, h1, h2, hev⟩ := silin_cell_grid D (n + p) s hs
    rw [hev, hev]
    by_cases hc : k0 / 2 ^ p = j
    · rw [if_pos hc, if_pos ((silin_cell_iff D n p j k0 s h1 h2).1 hc)]
    · rw [if_neg hc, if_neg (fun h => hc ((silin_cell_iff D n p j k0 s h1 h2).2 h))]
  · have hn : ¬ (D.grid n j < s) := by
      rw [← Subtype.coe_lt_coe, ← hs]; exact not_lt.2 (D.grid n j).2.1
    rw [if_neg (fun h => hn h.1)]
    exact silin_simpleEval_zero D _ _ s hs.symm.le ω
theorem silin_local_elem (D : MD T 𝓕 Q) (n p j : ℕ) (ℓ : Ω → ℝ) (ξ' : ℕ → Ω → ℝ)
    (t : Set.Icc (0 : ℝ) T) (ω : Ω) :
    D.elemInt (n + p) (fun k ω => if k / 2 ^ p = j then ℓ ω * ξ' k ω else 0) t ω =
      ℓ ω * (D.elemInt (n + p) ξ' (min (D.grid n (j + 1)) t) ω -
        D.elemInt (n + p) ξ' (min (D.grid n j) t) ω) := by
  unfold elemInt
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← silin_grid_refine D n p j, ← silin_grid_refine D n p (j + 1)]
  set G := D.grid (n + p) with hG
  have hdm := Nat.div_add_mod k (2 ^ p)
  have hmod := Nat.mod_lt k (show 0 < 2 ^ p by positivity)
  have hmod0 := Nat.zero_le (k % 2 ^ p)
  have hmono := silin_grid_mono D (n + p)
  rw [← hG] at hmono
  have a0 : G k ≤ G (k + 1) := hmono (Nat.le_succ k)
  have hjj : G (j * 2 ^ p) ≤ G ((j + 1) * 2 ^ p) := hmono (Nat.mul_le_mul_right _ (Nat.le_succ j))
  dsimp only
  by_cases hc : k / 2 ^ p = j
  · rw [if_pos hc]
    rw [hc] at hdm
    have a1 : G (j * 2 ^ p) ≤ G k := hmono (by rw [mul_comm]; linarith)
    have a2 : G (k + 1) ≤ G ((j + 1) * 2 ^ p) := hmono (by rw [add_mul, one_mul, mul_comm]; linarith)
    have e1 : min (G (k + 1)) (min (G ((j + 1) * 2 ^ p)) t) = min (G (k + 1)) t := by
      rw [← min_assoc, min_eq_left a2]
    have e2 : min (G k) (min (G ((j + 1) * 2 ^ p)) t) = min (G k) t := by
      rw [← min_assoc, min_eq_left (a0.trans a2)]
    have e3 : min (G (k + 1)) (min (G (j * 2 ^ p)) t) = min (G (j * 2 ^ p)) t := by
      rw [← min_assoc, min_eq_right (a1.trans a0)]
    have e4 : min (G k) (min (G (j * 2 ^ p)) t) = min (G (j * 2 ^ p)) t := by
      rw [← min_assoc, min_eq_right a1]
    rw [e1, e2, e3, e4]; ring
  · rw [if_neg hc]
    rcases Nat.lt_or_gt_of_ne hc with h | h
    · have hm : 2 ^ p * (k / 2 ^ p + 1) ≤ 2 ^ p * j := Nat.mul_le_mul_left _ h
      have a1 : G (k + 1) ≤ G (j * 2 ^ p) := hmono (by rw [mul_comm]; nlinarith)
      have e1 : min (G (k + 1)) (min (G ((j + 1) * 2 ^ p)) t) = min (G (k + 1)) t := by
        rw [← min_assoc, min_eq_left (a1.trans hjj)]
      have e2 : min (G k) (min (G ((j + 1) * 2 ^ p)) t) = min (G k) t := by
        rw [← min_assoc, min_eq_left (a0.trans (a1.trans hjj))]
      have e3 : min (G (k + 1)) (min (G (j * 2 ^ p)) t) = min (G (k + 1)) t := by
        rw [← min_assoc, min_eq_left a1]
      have e4 : min (G k) (min (G (j * 2 ^ p)) t) = min (G k) t := by
        rw [← min_assoc, min_eq_left (a0.trans a1)]
      rw [e1, e2, e3, e4]; ring
    · have hm : 2 ^ p * (j + 1) ≤ 2 ^ p * (k / 2 ^ p) := Nat.mul_le_mul_left _ h
      have a1 : G ((j + 1) * 2 ^ p) ≤ G k := hmono (by rw [mul_comm]; nlinarith)
      have e1 : min (G (k + 1)) (min (G ((j + 1) * 2 ^ p)) t) = min (G ((j + 1) * 2 ^ p)) t := by
        rw [← min_assoc, min_eq_right (a1.trans a0)]
      have e2 : min (G k) (min (G ((j + 1) * 2 ^ p)) t) = min (G ((j + 1) * 2 ^ p)) t := by
        rw [← min_assoc, min_eq_right a1]
      have e3 : min (G (k + 1)) (min (G (j * 2 ^ p)) t) = min (G (j * 2 ^ p)) t := by
        rw [← min_assoc, min_eq_right (hjj.trans (a1.trans a0))]
      have e4 : min (G k) (min (G (j * 2 ^ p)) t) = min (G (j * 2 ^ p)) t := by
        rw [← min_assoc, min_eq_right (hjj.trans a1)]
      rw [e1, e2, e3, e4]; ring
theorem silin_enorm_le_of_abs {x L : ℝ} (h : |x| ≤ L) : ‖x‖ₑ ≤ ‖L‖ₑ := by
  rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self L))
theorem silin_abel (N : ℕ) (h : ℝ) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range N, ((N : ℝ) * h - (k : ℝ) * h) * (g (k + 1) - g k) =
      h * ∑ k ∈ Finset.range N, g (k + 1) - (N : ℝ) * h * g 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : ∑ k ∈ Finset.range N, (((N + 1 : ℕ) : ℝ) * h - (k : ℝ) * h) * (g (k + 1) - g k) =
        ∑ k ∈ Finset.range N, ((N : ℝ) * h - (k : ℝ) * h) * (g (k + 1) - g k) +
          h * ∑ k ∈ Finset.range N, (g (k + 1) - g k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [Finset.sum_range_succ, e, ih, Finset.sum_range_sub (fun k => g k), Finset.sum_range_succ]
    push_cast; ring
theorem silin_ak_mem (hT : 0 < T) (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (k : ℝ) * T / 2 ^ m ∈ Set.Icc (0 : ℝ) T := by
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ h2]
  have : (k : ℝ) ≤ 2 ^ m := by exact_mod_cast hk
  nlinarith
theorem silin_riemann (hT : 0 < T) (G : ℝ → ℝ) (hG : Continuous G) :
    Tendsto (fun m : ℕ => (T / 2 ^ m) *
        ∑ k ∈ Finset.range (2 ^ m), G (((k + 1 : ℕ) : ℝ) * T / 2 ^ m))
      atTop (𝓝 (∫ s in (0 : ℝ)..T, G s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hUC := isCompact_Icc.uniformContinuousOn_of_continuous
    (hG.continuousOn (s := Set.Icc (0 : ℝ) T))
  rw [Metric.uniformContinuousOn_iff] at hUC
  obtain ⟨δ, hδ, hδG⟩ := hUC (ε / (T + 1)) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (silin_h_tendsto hT)) δ hδ
  refine ⟨N, fun m hm => ?_⟩
  have hh := hN m hm
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hpos : 0 < T / 2 ^ m := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hh
  set a : ℕ → ℝ := fun k => (k : ℝ) * T / 2 ^ m with ha
  have ha0 : a 0 = 0 := by simp [ha]
  have haN : a (2 ^ m) = T := by simp only [ha]; push_cast; field_simp
  have hstep : ∀ k, a (k + 1) - a k = T / 2 ^ m := by intro k; simp only [ha]; push_cast; ring
  have hint := intervalIntegral.sum_integral_adjacent_intervals (f := G) (μ := volume) (a := a)
    (n := 2 ^ m) (fun k _ => hG.intervalIntegrable _ _)
  rw [ha0, haN] at hint
  rw [← hint, Real.dist_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range (2 ^ m), |T / 2 ^ m * G (((k + 1 : ℕ) : ℝ) * T / 2 ^ m) -
      ∫ x in a k..a (k + 1), G x| ≤ ε / (T + 1) * (T / 2 ^ m) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have e : T / 2 ^ m * G (((k + 1 : ℕ) : ℝ) * T / 2 ^ m) = ∫ _ in a k..a (k + 1), G (a (k + 1)) := by
      rw [intervalIntegral.integral_const, hstep, smul_eq_mul]
    rw [e, ← intervalIntegral.integral_sub intervalIntegrable_const (hG.intervalIntegrable _ _)]
    have hle : a k ≤ a (k + 1) := by linarith [hstep k]
    have hmk := silin_ak_mem hT m k hk.le
    have hmk1 := silin_ak_mem hT m (k + 1) hk
    calc |∫ x in a k..a (k + 1), (G (a (k + 1)) - G x)|
        ≤ ε / (T + 1) * |a (k + 1) - a k| := by
          rw [← Real.norm_eq_abs]
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          rw [Set.uIoc_of_le hle] at hx
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          refine (hδG _ hmk1 x ⟨hmk.1.trans hx.1.le, hx.2.trans hmk1.2⟩ ?_).le
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.2])]
          linarith [hx.1, hstep k]
      _ = ε / (T + 1) * (T / 2 ^ m) := by rw [hstep, abs_of_pos hpos]
  calc |∑ k ∈ Finset.range (2 ^ m), (T / 2 ^ m * G (((k + 1 : ℕ) : ℝ) * T / 2 ^ m) -
        ∫ x in a k..a (k + 1), G x)|
      ≤ ∑ k ∈ Finset.range (2 ^ m), |T / 2 ^ m * G (((k + 1 : ℕ) : ℝ) * T / 2 ^ m) -
        ∫ x in a k..a (k + 1), G x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (2 ^ m), ε / (T + 1) * (T / 2 ^ m) := Finset.sum_le_sum hterm
    _ = ε / (T + 1) * T := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; field_simp
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
theorem silin_tau_abel (D : MD T 𝓕 Q) (m : ℕ) (ω : Ω) :
    D.elemInt m (fun k _ => T - (D.grid m k : ℝ)) D.tT ω =
      (T / 2 ^ m) * ∑ k ∈ Finset.range (2 ^ m), (D.M (D.grid m (k + 1)) ω - D.M D.t0 ω) := by
  unfold elemInt
  have hT := D.hT
  have hN : ((2 ^ m : ℕ) : ℝ) * (T / 2 ^ m) = T := by push_cast; field_simp
  set g : ℕ → ℝ := fun k => D.M (D.grid m k) ω - D.M D.t0 ω with hg
  have hg0 : g 0 = 0 := by simp [hg, silin_grid_zero]
  calc ∑ k ∈ Finset.range (2 ^ m), (T - (D.grid m k : ℝ)) *
        (D.M (min (D.grid m (k + 1)) D.tT) ω - D.M (min (D.grid m k) D.tT) ω)
      = ∑ k ∈ Finset.range (2 ^ m), (((2 ^ m : ℕ) : ℝ) * (T / 2 ^ m) - (k : ℝ) * (T / 2 ^ m)) *
          (g (k + 1) - g k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [min_eq_left (silin_grid_le_tT D m _), min_eq_left (silin_grid_le_tT D m _),
          silin_grid_val D m k hk.le, hN]
        simp only [hg]; ring
    _ = (T / 2 ^ m) * ∑ k ∈ Finset.range (2 ^ m), g (k + 1) -
          ((2 ^ m : ℕ) : ℝ) * (T / 2 ^ m) * g 0 := silin_abel _ _ _
    _ = _ := by rw [hg0, mul_zero, sub_zero]
theorem silin_ident {μ : Measure Ω} (f : ℕ → Ω → ℝ) (hf : ∀ m, Measurable (f m))
    (g : Ω → ℝ) (hg : Measurable g) (G : Ω → ℝ)
    (hpt : ∀ ω, Tendsto (fun m => f m ω) atTop (𝓝 (G ω)))
    (hL : Tendsto (fun m => ∫⁻ ω, ‖f m ω - g ω‖ₑ ^ 2 ∂μ) atTop (𝓝 0)) : g =ᵐ[μ] G := by
  have hGm : Measurable G := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 hpt)
  have hlim : ∀ ω, Tendsto (fun m => ‖f m ω - g ω‖ₑ ^ 2) atTop (𝓝 (‖G ω - g ω‖ₑ ^ 2)) :=
    fun ω => ((ENNReal.continuous_pow 2).tendsto _).comp
      ((continuous_enorm.tendsto _).comp ((hpt ω).sub_const _))
  have key : ∫⁻ ω, ‖G ω - g ω‖ₑ ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ zero_le
    calc ∫⁻ ω, ‖G ω - g ω‖ₑ ^ 2 ∂μ
        = ∫⁻ ω, liminf (fun m => ‖f m ω - g ω‖ₑ ^ 2) atTop ∂μ :=
          lintegral_congr fun ω => (hlim ω).liminf_eq.symm
      _ ≤ liminf (fun m => ∫⁻ ω, ‖f m ω - g ω‖ₑ ^ 2 ∂μ) atTop :=
          lintegral_liminf_le fun m => ((hf m).sub hg).enorm.pow_const 2
      _ = 0 := hL.liminf_eq
  have := silin_ae_zero_of_lintegral (hGm.sub hg) key
  filter_upwards [this] with ω hω
  exact (sub_eq_zero.1 hω).symm
theorem silin_SI_add_of_prog [IsProbabilityMeasure Q] (D : MD T 𝓕 Q)
    {φ ψ I J : Set.Icc (0 : ℝ) T → Ω → ℝ} (hψ : IsStronglyProgressive 𝓕 ψ)
    (hI : D.IsSI φ I) (hJ : D.IsSI ψ J) :
    D.IsSI (fun s ω => φ s ω + ψ s ω) (fun t ω => I t ω + J t ω) :=
  silin_SI_add_of_meas D (silin_prog_joint_T D hψ).measurable hI hJ
theorem SI_add [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ ψ I J : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hI : D.IsSI φ I) (hJ : D.IsSI ψ J) (hψ : Measurable fun p : Ω × ℝ => ψ (D.pr p.2) p.1) :
    D.IsSI (fun s ω => φ s ω + ψ s ω) (fun t ω => I t ω + J t ω) :=
  silin_SI_add_of_meas D hψ hI hJ
theorem measurable_pr_det (D : MD T 𝓕 Q) {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun p : Ω × ℝ => g ((D.pr p.2 : ℝ)) :=
  hg.comp (measurable_subtype_coe.comp (continuous_projIcc.measurable.comp measurable_snd))
theorem SI_smul [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (c : ℝ) (hI : D.IsSI φ I) :
    D.IsSI (fun s ω => c * φ s ω) (fun t ω => c * I t ω) := by
  obtain ⟨hm, nn, ξ, hξ, hB, herr, hconv⟩ := hI
  have hc : ‖c‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  refine ⟨fun t => (hm t).const_mul c, nn, fun m k ω => c * ξ m k ω,
    fun m k => (hξ m k).const_mul c, fun m => ?_, ?_, fun t => ?_⟩
  · obtain ⟨B, hB⟩ := hB m
    exact ⟨|c| * B, fun k ω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB k ω) (abs_nonneg c)⟩
  · have e : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval (nn m) (fun k ω => c * ξ m k ω) (D.pr s) ω - c * φ (D.pr s) ω‖ₑ ^ 2
          ∂volume ∂Q = ‖c‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval (nn m) (ξ m) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := by
      intro m
      rw [← lintegral_const_mul' _ _ hc]
      congr 1; funext ω
      rw [← lintegral_const_mul' _ _ hc]
      congr 1; funext s
      rw [silin_simpleEval_smul, ← mul_sub, silin_enorm_mul_sq]
    simp_rw [e]
    simpa using ENNReal.Tendsto.const_mul herr (Or.inr hc)
  · have e : ∀ m, ∫⁻ ω, ‖D.elemInt (nn m) (fun k ω => c * ξ m k ω) t ω - c * I t ω‖ₑ ^ 2 ∂Q =
        ‖c‖ₑ ^ 2 * ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) t ω - I t ω‖ₑ ^ 2 ∂Q := by
      intro m
      rw [← lintegral_const_mul' _ _ hc]
      congr 1; funext ω
      rw [silin_elemInt_smul, ← mul_sub, silin_enorm_mul_sq]
    simp_rw [e]
    simpa using ENNReal.Tendsto.const_mul (hconv t) (Or.inr hc)
theorem SI_one [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) :
    D.IsSI (fun _ _ => 1) (fun t ω => D.M t ω - D.M D.t0 ω) := by
  refine ⟨fun t => (D.mart.1 t).sub ((D.mart.1 D.t0).mono (𝓕.mono (silin_t0_le D t))),
    fun _ => 0, fun _ _ _ => 1, fun _ _ => stronglyMeasurable_const, fun _ => ⟨1, fun _ _ => by simp⟩,
    ?_, fun t => ?_⟩
  · have e : ∀ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval 0 (fun _ _ => 1) (D.pr s) ω - 1‖ₑ ^ 2 = 0 := by
      intro ω
      rw [← lintegral_zero (μ := volume.restrict (Set.Ioc (0 : ℝ) T))]
      refine setLIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
      have h1 := silin_pr_val D s hs.1.le hs.2
      rw [silin_simpleEval_cell D 0 _ 0 (by norm_num) (D.pr s) (by rw [h1]; simpa using hs.1)
        (by rw [h1]; simpa using hs.2)]
      simp
    simp only [e, lintegral_zero]
    exact tendsto_const_nhds
  · have e : ∀ ω, D.elemInt 0 (fun _ _ => 1) t ω = D.M t ω - D.M D.t0 ω := by
      intro ω
      unfold elemInt
      simp only [pow_zero, Finset.range_one, Finset.sum_singleton, one_mul, zero_add]
      have h1 : D.grid 0 1 = D.tT := by simpa using silin_grid_top D 0
      rw [h1, silin_grid_zero, min_eq_right (silin_le_tT D t), min_eq_left (silin_t0_le D t)]
    simp only [e, sub_self, enorm_zero]
    simp
theorem SI_step [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (n : ℕ) (z : ℕ → ℝ) :
    D.IsSI (D.simpleEval n (fun k _ => z k)) (D.elemInt n (fun k _ => z k)) := by
  set z' : ℕ → ℝ := fun k => if k < 2 ^ n then z k else 0 with hz'
  have hs : D.simpleEval n (fun k _ => z' k) = D.simpleEval n (fun k _ => z k) := by
    funext s ω; unfold simpleEval
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk; simp [hz', hk]
  have he : D.elemInt n (fun k _ => z' k) = D.elemInt n (fun k _ => z k) := by
    funext s ω; unfold elemInt
    refine Finset.sum_congr rfl (fun k hk => ?_)
    rw [Finset.mem_range] at hk; simp [hz', hk]
  refine ⟨fun t => ?_, fun _ => n, fun _ k _ => z' k, fun _ _ => stronglyMeasurable_const,
    fun _ => ⟨∑ k ∈ Finset.range (2 ^ n), |z k|, fun k _ => ?_⟩, ?_, fun t => ?_⟩
  · rw [← he]; exact silin_elemInt_sm D n _ (fun _ => stronglyMeasurable_const) t
  · by_cases hk : k < 2 ^ n
    · simp only [hz', hk, if_true]
      exact Finset.single_le_sum (f := fun k => |z k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hk)
    · simp only [hz', hk, if_false, abs_zero]
      exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · simp only [hs, sub_self, enorm_zero]
    simp
  · simp only [he, sub_self, enorm_zero]
    simp
theorem SI_tau [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) :
    ∃ J, D.IsSI (fun s _ => T - (s : ℝ)) J ∧
      J D.tT =ᵐ[Q] fun ω => ∫ s in (0 : ℝ)..T, (D.M (D.pr s) ω - D.M D.t0 ω) := by
  have hT := D.hT
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set φ0 : Set.Icc (0 : ℝ) T → Ω → ℝ := fun s _ => T - (s : ℝ) with hφ0
  have hprog : IsStronglyProgressive 𝓕 φ0 := fun i => by
    have hf : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Set.Iic i × Ω => p.1) :=
      @measurable_fst _ _ Subtype.instMeasurableSpace (𝓕 i)
    have : Measurable[Subtype.instMeasurableSpace.prod (𝓕 i)]
        (fun p : Set.Iic i × Ω => T - (((p.1 : Set.Icc (0 : ℝ) T)) : ℝ)) :=
      measurable_const.sub (measurable_subtype_coe.comp (measurable_subtype_coe.comp hf))
    exact this.stronglyMeasurable
  have hφB : ∀ s ω, |φ0 s ω| ≤ T := fun s ω => by
    simp only [hφ0]; rw [abs_le]; constructor <;> linarith [s.2.1, s.2.2]
  obtain ⟨J, hJ⟩ := exists_SI D φ0 hprog T hφB
  refine ⟨J, hJ, ?_⟩
  obtain ⟨hm, nn, ξ, hξ, hB, herr, hconv⟩ := hJ
  choose Bm hBm using hB
  set z : ℕ → ℕ → Ω → ℝ := fun m k _ => T - (D.grid m k : ℝ) with hz
  have hzB : ∀ m k ω, |z m k ω| ≤ T := fun m k ω => by
    simp only [hz]; rw [abs_le]; constructor <;> linarith [(D.grid m k).2.1, (D.grid m k).2.2]
  have hzm : ∀ m k, StronglyMeasurable[𝓕 (D.grid m k)] (z m k) :=
    fun _ _ => stronglyMeasurable_const
  have herrf : Tendsto (fun m => ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
      ‖D.simpleEval m (z m) (D.pr s) ω - φ0 (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q) atTop (𝓝 0) := by
    have hle : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval m (z m) (D.pr s) ω - φ0 (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q ≤
        ENNReal.ofReal ((T / 2 ^ m) ^ 2) * ENNReal.ofReal T := by
      intro m
      calc _ ≤ ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T, ENNReal.ofReal ((T / 2 ^ m) ^ 2) ∂volume ∂Q := by
            refine lintegral_mono fun ω => setLIntegral_mono measurable_const (fun s hs => ?_)
            obtain ⟨k, hk, h1, h2⟩ := silin_cell_exists hT m s hs.1 hs.2
            have hps := silin_pr_val D s hs.1.le hs.2
            rw [silin_simpleEval_cell D m _ k hk (D.pr s) (by rw [hps]; exact h1)
              (by rw [hps]; exact h2), silin_enorm_sq]
            apply ENNReal.ofReal_le_ofReal
            simp only [hz, hφ0, hps, silin_grid_val D m k hk.le]
            have e : T - k * T / 2 ^ m - (T - s) = s - k * T / 2 ^ m := by ring
            have h3 : ((k : ℝ) + 1) * T / 2 ^ m = k * T / 2 ^ m + T / 2 ^ m := by ring
            rw [e]
            exact pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ = ENNReal.ofReal ((T / 2 ^ m) ^ 2) * ENNReal.ofReal T := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, lintegral_const, measure_univ,
              mul_one]
    have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal ((T / 2 ^ m) ^ 2)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((silin_h_tendsto hT).pow 2)
      simpa using this
    have : Tendsto (fun m : ℕ => ENNReal.ofReal ((T / 2 ^ m) ^ 2) * ENNReal.ofReal T) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const h1 (Or.inr ENNReal.ofReal_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => zero_le) hle
  set f : ℕ → Ω → ℝ := fun m => D.elemInt m (z m) D.tT with hf
  have hfm : ∀ m, Measurable (f m) := fun m =>
    ((silin_elemInt_sm D m (z m) (hzm m) D.tT).mono (𝓕.le _)).measurable
  have hem : ∀ m, Measurable (D.elemInt (nn m) (ξ m) D.tT) := fun m =>
    ((silin_elemInt_sm D (nn m) (ξ m) (hξ m) D.tT).mono (𝓕.le _)).measurable
  have hJm : Measurable (J D.tT) := ((hm _).mono (𝓕.le _)).measurable
  have hA : Tendsto (fun m => ∫⁻ ω, ‖f m ω - D.elemInt (nn m) (ξ m) D.tT ω‖ₑ ^ 2 ∂Q) atTop
      (𝓝 0) := by
    have hle : ∀ m, ∫⁻ ω, ‖f m ω - D.elemInt (nn m) (ξ m) D.tT ω‖ₑ ^ 2 ∂Q ≤
        ENNReal.ofReal D.S * (2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval m (z m) (D.pr s) ω - φ0 (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q +
          2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn m) (ξ m) (D.pr s) ω - φ0 (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q) := by
      intro m
      obtain ⟨L, ζ, hζ, hζB, hel, hse⟩ := silin_combine D m (nn m) (z m) (ξ m) 1 (-1)
        (hzm m) (hξ m) T (Bm m) (hzB m) (hBm m)
      calc ∫⁻ ω, ‖f m ω - D.elemInt (nn m) (ξ m) D.tT ω‖ₑ ^ 2 ∂Q
          = ∫⁻ ω, ‖D.elemInt L ζ D.tT ω‖ₑ ^ 2 ∂Q := by
            congr 1; funext ω; rw [hel]; simp only [hf]; ring_nf
        _ ≤ ENNReal.ofReal D.S * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
            ‖D.simpleEval L ζ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := silin_iso D L ζ hζ _ hζB _
        _ ≤ _ := by
            gcongr
            exact silin_dist_le D hprog m (nn m) (z m) (ξ m) (fun _ => measurable_const)
              (fun k => ((hξ m k).mono (𝓕.le _)).measurable) (D.simpleEval L ζ)
              (fun s ω => by rw [hse]; ring)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    have := ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul herrf (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul herr (Or.inr h2))) (Or.inr (ENNReal.ofReal_ne_top (r := D.S)))
    simpa using this
  have hfJ : Tendsto (fun m => ∫⁻ ω, ‖f m ω - J D.tT ω‖ₑ ^ 2 ∂Q) atTop (𝓝 0) := by
    have hle : ∀ m, ∫⁻ ω, ‖f m ω - J D.tT ω‖ₑ ^ 2 ∂Q ≤
        2 * ∫⁻ ω, ‖f m ω - D.elemInt (nn m) (ξ m) D.tT ω‖ₑ ^ 2 ∂Q +
        2 * ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) D.tT ω - J D.tT ω‖ₑ ^ 2 ∂Q := by
      intro m
      have hgm : Measurable (fun ω => 2 * ‖D.elemInt (nn m) (ξ m) D.tT ω - J D.tT ω‖ₑ ^ 2) :=
        (((hem m).sub hJm).enorm.pow_const 2).const_mul 2
      rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
        ← lintegral_add_right _ hgm]
      refine lintegral_mono fun ω => ?_
      have e : f m ω - J D.tT ω = (f m ω - D.elemInt (nn m) (ξ m) D.tT ω) +
          (D.elemInt (nn m) (ξ m) D.tT ω - J D.tT ω) := by ring
      rw [e]; exact silin_enorm_add_sq _ _
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
    have := (ENNReal.Tendsto.const_mul hA (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul (hconv D.tT) (Or.inr h2))
    simpa using this
  have hpr : Continuous D.pr := by unfold MD.pr; exact continuous_projIcc
  have hpt : ∀ ω, Tendsto (fun m => f m ω) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, (D.M (D.pr s) ω - D.M D.t0 ω))) := by
    intro ω
    have hG : Continuous (fun s : ℝ => D.M (D.pr s) ω - D.M D.t0 ω) :=
      ((D.cont ω).comp hpr).sub continuous_const
    refine (silin_riemann hT _ hG).congr (fun m => ?_)
    rw [hf]
    exact (silin_tau_abel D m ω).symm
  exact silin_ident f hfm (J D.tT) hJm _ hpt hfJ
theorem SI_local [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) {φ I : Set.Icc (0 : ℝ) T → Ω → ℝ}
    (hφ : IsStronglyProgressive 𝓕 φ) (B : ℝ) (hB : ∀ s ω, |φ s ω| ≤ B) (hI : D.IsSI φ I)
    (n j : ℕ) (ℓ : Ω → ℝ) (hℓ : StronglyMeasurable[𝓕 (D.grid n j)] ℓ) (L : ℝ)
    (hL : ∀ ω, |ℓ ω| ≤ L) :
    ∃ J, D.IsSI (fun s ω => if D.grid n j < s ∧ s ≤ D.grid n (j + 1) then ℓ ω * φ s ω else 0) J ∧
      J D.tT =ᵐ[Q] fun ω => ℓ ω * (I (D.grid n (j + 1)) ω - I (D.grid n j) ω) := by
  obtain ⟨hm, nn, ξ, hξ, hB, herr, hconv⟩ := hI
  choose Bm hBm using hB
  obtain ⟨K, hK⟩ : ∃ K : ℕ → ℕ, K = fun m => max (nn m) n := ⟨_, rfl⟩
  have hp : ∀ m, n + (K m - n) = K m := fun m => by
    rw [hK]; exact Nat.add_sub_cancel' (le_max_right _ _)
  have hq : ∀ m, nn m + (K m - nn m) = K m := fun m => by
    rw [hK]; exact Nat.add_sub_cancel' (le_max_left _ _)
  set ξ' : ℕ → ℕ → Ω → ℝ := fun m k => ξ m (k / 2 ^ (K m - nn m)) with hξ'
  set ζ : ℕ → ℕ → Ω → ℝ := fun m k ω =>
    if k / 2 ^ (K m - n) = j then ℓ ω * ξ' m k ω else 0 with hζ
  have hsimp : ∀ m s ω, D.simpleEval (K m) (ζ m) s ω =
      if D.grid n j < s ∧ s ≤ D.grid n (j + 1) then ℓ ω * D.simpleEval (nn m) (ξ m) s ω
      else 0 := by
    intro m s ω
    have h1 := silin_local_simple D n (K m - n) j ℓ (ξ' m) s ω
    have h2 := silin_simpleEval_refine D (nn m) (K m - nn m) (ξ m)
    rw [hp m] at h1; rw [hq m] at h2
    rw [h1, h2]
  have helem : ∀ m t ω, D.elemInt (K m) (ζ m) t ω =
      ℓ ω * (D.elemInt (nn m) (ξ m) (min (D.grid n (j + 1)) t) ω -
        D.elemInt (nn m) (ξ m) (min (D.grid n j) t) ω) := by
    intro m t ω
    have h1 := silin_local_elem D n (K m - n) j ℓ (ξ' m) t ω
    have h2 := silin_elemInt_refine D (nn m) (K m - nn m) (ξ m)
    rw [hp m] at h1; rw [hq m] at h2
    rw [h1, h2]
  have hℓL : ∀ ω, ‖ℓ ω‖ₑ ^ 2 ≤ ‖L‖ₑ ^ 2 := fun ω => by
    gcongr; exact silin_enorm_le_of_abs (hL ω)
  have hcL : ‖L‖ₑ ^ 2 ≠ ⊤ := ENNReal.pow_ne_top enorm_ne_top
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  refine ⟨fun t ω => ℓ ω * (I (min (D.grid n (j + 1)) t) ω - I (min (D.grid n j) t) ω),
    ⟨fun t => ?_, K, ζ, fun m k => ?_, fun m => ⟨|L| * |Bm m|, fun k ω => ?_⟩, ?_, fun t => ?_⟩,
    Filter.Eventually.of_forall fun ω => ?_⟩
  · 
    by_cases h : D.grid n j ≤ t
    · exact (hℓ.mono (𝓕.mono h)).mul (((hm _).mono (𝓕.mono (min_le_right _ _))).sub
        ((hm _).mono (𝓕.mono (min_le_right _ _))))
    · push Not at h
      have e1 : min (D.grid n (j + 1)) t = t :=
        min_eq_right (h.le.trans (silin_grid_mono D n (Nat.le_succ j)))
      have e2 : min (D.grid n j) t = t := min_eq_right h.le
      simp only [e1, e2, sub_self, mul_zero]
      exact stronglyMeasurable_const
  · 
    by_cases hc : k / 2 ^ (K m - n) = j
    · have g1 := silin_grid_div_le D n (K m - n) k
      rw [hp m, hc] at g1
      have g2 := silin_grid_div_le D (nn m) (K m - nn m) k
      rw [hq m] at g2
      have : ζ m k = fun ω => ℓ ω * ξ m (k / 2 ^ (K m - nn m)) ω := by
        funext ω; simp only [hζ, hξ', if_pos hc]
      rw [this]
      exact (hℓ.mono (𝓕.mono g1)).mul ((hξ m _).mono (𝓕.mono g2))
    · have : ζ m k = fun _ => 0 := by funext ω; simp only [hζ, if_neg hc]
      rw [this]; exact stronglyMeasurable_const
  · 
    simp only [hζ, hξ']
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul ((hL ω).trans (le_abs_self L)) ((hBm m _ ω).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
    · rw [abs_zero]; positivity
  · 
    have hle : ∀ m, ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
        ‖D.simpleEval (K m) (ζ m) (D.pr s) ω -
          (if D.grid n j < D.pr s ∧ D.pr s ≤ D.grid n (j + 1) then ℓ ω * φ (D.pr s) ω else 0)‖ₑ ^ 2
          ∂volume ∂Q ≤
        ‖L‖ₑ ^ 2 * ∫⁻ ω, ∫⁻ s in Set.Ioc (0 : ℝ) T,
          ‖D.simpleEval (nn m) (ξ m) (D.pr s) ω - φ (D.pr s) ω‖ₑ ^ 2 ∂volume ∂Q := by
      intro m
      rw [← lintegral_const_mul' _ _ hcL]
      refine lintegral_mono fun ω => ?_
      rw [← lintegral_const_mul' _ _ hcL]
      refine lintegral_mono fun s => ?_
      rw [hsimp]
      split_ifs
      · rw [← mul_sub, silin_enorm_mul_sq]
        exact mul_le_mul' (hℓL ω) le_rfl
      · simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => zero_le) hle
    simpa using ENNReal.Tendsto.const_mul herr (Or.inr hcL)
  · 
    set u1 := min (D.grid n (j + 1)) t
    set u0 := min (D.grid n j) t
    have hle : ∀ m, ∫⁻ ω, ‖D.elemInt (K m) (ζ m) t ω -
          ℓ ω * (I u1 ω - I u0 ω)‖ₑ ^ 2 ∂Q ≤
        ‖L‖ₑ ^ 2 * (2 * ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) u1 ω - I u1 ω‖ₑ ^ 2 ∂Q +
          2 * ∫⁻ ω, ‖D.elemInt (nn m) (ξ m) u0 ω - I u0 ω‖ₑ ^ 2 ∂Q) := by
      intro m
      have hgm : Measurable (fun ω => 2 * ‖D.elemInt (nn m) (ξ m) u0 ω - I u0 ω‖ₑ ^ 2) :=
        ((((silin_elemInt_sm D _ _ (hξ m) u0).sub (hm u0)).mono (𝓕.le _)).measurable.enorm.pow_const
          2).const_mul 2
      rw [← lintegral_const_mul' _ _ h2, ← lintegral_const_mul' _ _ h2,
        ← lintegral_add_right _ hgm, ← lintegral_const_mul' _ _ hcL]
      refine lintegral_mono fun ω => ?_
      rw [helem]
      have e : ℓ ω * (D.elemInt (nn m) (ξ m) u1 ω - D.elemInt (nn m) (ξ m) u0 ω) -
          ℓ ω * (I u1 ω - I u0 ω) = ℓ ω * ((D.elemInt (nn m) (ξ m) u1 ω - I u1 ω) +
            -(D.elemInt (nn m) (ξ m) u0 ω - I u0 ω)) := by ring
      rw [e, silin_enorm_mul_sq]
      have := silin_enorm_add_sq (D.elemInt (nn m) (ξ m) u1 ω - I u1 ω)
        (-(D.elemInt (nn m) (ξ m) u0 ω - I u0 ω))
      rw [enorm_neg] at this
      exact mul_le_mul' (hℓL ω) this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => zero_le) hle
    have := ENNReal.Tendsto.const_mul ((ENNReal.Tendsto.const_mul (hconv u1) (Or.inr h2)).add
      (ENNReal.Tendsto.const_mul (hconv u0) (Or.inr h2))) (Or.inr hcL)
    simpa using this
  · simp only [min_eq_left (silin_grid_le_tT D n _)]
end MD
end DRS


