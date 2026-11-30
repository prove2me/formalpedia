-- Prove2me | Definitions.hex_c1.hex_20.Def_DRSB_Base
-- name    : DRSB_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:21:48.39123+00:00
-- url     : https://prove2.me/theorems/c120721b-cc8c-57ac-82c4-4e1af86be984
-- title:
--   Continuous martingale data and the exponential martingale identity
-- statement:
--   Abstract martingale data on a filtration indexed by $[0,T]$: a continuous martingale $M$ such that $M^2-\int_0^{\cdot}a_s\,ds$ is a martingale, with $0\le a\le S$ progressive. Proves the conditional exponential identity $\mathbb E\big[\mathbf 1_G\,e^{c(M_t-M_s)-\frac{c^2}{2}(A_t-A_s)}\big]=\mathbb P(G)$ for bounded $\mathcal F_s$-measurable $c$ and $G\in\mathcal F_s$, without Itô calculus (dyadic stopping and a discrete Taylor argument).
--
--   Part of the Lean library proving the second-best value formula of Proposition 3.2.
-- source:
--   Aïd, Possamaï, Touzi, Optimal electricity demand response contracting with responsiveness incentives, arXiv:1810.09063v3, Proposition 3.2 (p. 11) and Appendix A.3 (pp. 28-31)

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace DRS
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
structure MD (T : ℝ) (𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ) (Q : Measure Ω) where
  hT : 0 < T
  M : Set.Icc (0 : ℝ) T → Ω → ℝ
  a : Set.Icc (0 : ℝ) T → Ω → ℝ
  S : ℝ
  cont : ∀ ω, Continuous (fun t => M t ω)
  a_nonneg : ∀ t ω, 0 ≤ a t ω
  a_le : ∀ t ω, a t ω ≤ S
  a_prog : IsStronglyProgressive 𝓕 a
  mart : Martingale M 𝓕 Q
  mart2 : Martingale (fun t ω => M t ω ^ 2 -
    ∫ s in (0 : ℝ)..(t : ℝ), a (Set.projIcc 0 T hT.le s) ω) 𝓕 Q
namespace MD
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
noncomputable def pr (D : MD T 𝓕 Q) (s : ℝ) : Set.Icc (0 : ℝ) T := Set.projIcc 0 T D.hT.le s
noncomputable def A (D : MD T 𝓕 Q) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in (0 : ℝ)..t, D.a (D.pr s) ω
noncomputable def qv (D : MD T 𝓕 Q) (φ : Set.Icc (0 : ℝ) T → Ω → ℝ) (s t : ℝ) (ω : Ω) : ℝ :=
  ∫ u in s..t, φ (D.pr u) ω ^ 2 * D.a (D.pr u) ω
def t0 (D : MD T 𝓕 Q) : Set.Icc (0 : ℝ) T := ⟨0, le_rfl, D.hT.le⟩
def tT (D : MD T 𝓕 Q) : Set.Icc (0 : ℝ) T := ⟨T, D.hT.le, le_rfl⟩
noncomputable def grid (D : MD T 𝓕 Q) (n k : ℕ) : Set.Icc (0 : ℝ) T := D.pr (k * T / 2 ^ n)
lemma lexp_mart_weight [IsFiniteMeasure Q] {X : Set.Icc (0:ℝ) T → Ω → ℝ} (hX : Martingale X 𝓕 Q)
    {u v : Set.Icc (0:ℝ) T} (huv : u ≤ v) {W : Ω → ℝ} (hW : StronglyMeasurable[𝓕 u] W)
    (hWX : Integrable (W * X v) Q) :
    ∫ ω, (W * X v) ω ∂Q = ∫ ω, (W * X u) ω ∂Q := by
  have h1 : Q[W * X v | 𝓕 u] =ᵐ[Q] W * Q[X v | 𝓕 u] :=
    condExp_mul_of_stronglyMeasurable_left hW hWX (hX.integrable v)
  have h2 := hX.condExp_ae_eq huv
  rw [← integral_condExp (𝓕.le u)]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with ω h1 h2
  rw [h1]
  simp [h2]
lemma lexp_pr_coe (D : MD T 𝓕 Q) (v : Set.Icc (0:ℝ) T) : D.pr (v : ℝ) = v := by
  simp [pr]
lemma lexp_pr_mono (D : MD T 𝓕 Q) : Monotone D.pr := Set.monotone_projIcc D.hT.le
lemma lexp_a_sec (D : MD T 𝓕 Q) (ω : Ω) : Measurable (fun r : ℝ => D.a (D.pr r) ω) := by
  let i : Set.Icc (0:ℝ) T := ⟨T, D.hT.le, le_rfl⟩
  have h := (D.a_prog i).measurable
  have hm : @Measurable _ _ _ (@MeasurableSpace.prod _ _ Subtype.instMeasurableSpace (𝓕 i))
      (fun r : Set.Icc (0:ℝ) T =>
        ((⟨r, show r ≤ i from Subtype.mk_le_mk.mpr r.2.2⟩ : Set.Iic i), ω)) :=
    by
      apply Measurable.prodMk
      · exact measurable_id.subtype_mk
      · exact measurable_const
  have h2 : Measurable (fun r : Set.Icc (0:ℝ) T => D.a r ω) := h.comp hm
  exact h2.comp (continuous_projIcc (h := D.hT.le)).measurable
lemma lexp_a_ii (D : MD T 𝓕 Q) (ω : Ω) (u v : ℝ) :
    IntervalIntegrable (fun r : ℝ => D.a (D.pr r) ω) MeasureTheory.volume u v := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => D.S) intervalIntegrable_const
    (lexp_a_sec D ω).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun r => ?_
  show ‖D.a (D.pr r) ω‖ ≤ D.S
  rw [Real.norm_eq_abs, abs_of_nonneg (D.a_nonneg _ _)]
  exact D.a_le _ _
lemma lexp_A_sub (D : MD T 𝓕 Q) (ω : Ω) (u v : ℝ) :
    D.A v ω - D.A u ω = ∫ r in u..v, D.a (D.pr r) ω := by
  unfold A
  rw [intervalIntegral.integral_interval_sub_left (lexp_a_ii D ω 0 v) (lexp_a_ii D ω 0 u)]
lemma lexp_A_mono (D : MD T 𝓕 Q) (ω : Ω) {u v : ℝ} (huv : u ≤ v) : D.A u ω ≤ D.A v ω := by
  have := lexp_A_sub D ω u v
  have h0 : 0 ≤ ∫ r in u..v, D.a (D.pr r) ω :=
    intervalIntegral.integral_nonneg huv fun r _ => D.a_nonneg _ _
  linarith
lemma lexp_A_lip (D : MD T 𝓕 Q) (ω : Ω) {u v : ℝ} (huv : u ≤ v) :
    D.A v ω - D.A u ω ≤ D.S * (v - u) := by
  rw [lexp_A_sub]
  have := intervalIntegral.integral_mono_on huv (lexp_a_ii D ω u v) intervalIntegrable_const
    (fun r _ => D.a_le (D.pr r) ω)
  simpa [mul_comm] using this
lemma lexp_A_cont (D : MD T 𝓕 Q) (ω : Ω) : Continuous (fun v => D.A v ω) := by
  unfold A
  exact intervalIntegral.continuous_primitive (fun u v => lexp_a_ii D ω u v) 0
lemma lexp_M_meas (D : MD T 𝓕 Q) (v : Set.Icc (0:ℝ) T) : StronglyMeasurable[𝓕 v] (D.M v) :=
  D.mart.1 v
lemma lexp_A_meas (D : MD T 𝓕 Q) (v : Set.Icc (0:ℝ) T) :
    StronglyMeasurable[𝓕 v] (D.A (v : ℝ)) := by
  have h1 := D.mart2.1 v
  have h2 := (lexp_M_meas D v).pow 2
  have : D.A (v : ℝ) = fun ω => D.M v ω ^ 2 - (D.M v ω ^ 2 - D.A (v:ℝ) ω) := by
    funext ω; ring
  rw [this]
  exact h2.sub h1
noncomputable def lexpX1 (D : MD T 𝓕 Q) (s v : ℝ) (ω : Ω) : ℝ := D.M (D.pr v) ω - D.M (D.pr s) ω
lemma lexp_X1_cont (D : MD T 𝓕 Q) (s : ℝ) (ω : Ω) : Continuous (fun v => D.lexpX1 s v ω) := by
  unfold lexpX1
  exact ((D.cont ω).comp (continuous_projIcc (h := D.hT.le))).sub continuous_const
lemma lexp_X1_self (D : MD T 𝓕 Q) (s : ℝ) (ω : Ω) : D.lexpX1 s s ω = 0 := by
  simp [lexpX1]
end MD
noncomputable def lexpG (s t : ℝ) (n j : ℕ) : ℝ := s + ((min j (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n
lemma lexpG_mem {s t : ℝ} (hst : s ≤ t) (n j : ℕ) : s ≤ lexpG s t n j ∧ lexpG s t n j ≤ t := by
  unfold lexpG
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  have hm : ((min j (2 ^ n) : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast min_le_right _ _
  have hm0 : (0:ℝ) ≤ ((min j (2 ^ n) : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have : 0 ≤ ((min j (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n := by
      apply div_nonneg _ h2.le; exact mul_nonneg hm0 (by linarith)
    linarith
  · have : ((min j (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n ≤ t - s := by
      rw [div_le_iff₀ h2]; nlinarith
    linarith
lemma lexpG_mono {s t : ℝ} (hst : s ≤ t) (n : ℕ) : Monotone (lexpG s t n) := by
  intro i j hij
  unfold lexpG
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  have : ((min i (2 ^ n) : ℕ) : ℝ) ≤ ((min j (2 ^ n) : ℕ) : ℝ) := by
    exact_mod_cast min_le_min_right _ hij
  have : ((min i (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n ≤ ((min j (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n := by
    apply div_le_div_of_nonneg_right _ h2.le
    exact mul_le_mul_of_nonneg_right this (by linarith)
  linarith
lemma lexpG_refine (s t : ℝ) (n k j : ℕ) : lexpG s t (n + k) (j * 2 ^ k) = lexpG s t n j := by
  unfold lexpG
  have : min (j * 2 ^ k) (2 ^ (n + k)) = min j (2 ^ n) * 2 ^ k := by
    rw [pow_add, min_mul_mul_right]
  rw [this]
  push_cast
  rw [pow_add]
  field_simp
lemma lexpG_zero (s t : ℝ) (n : ℕ) : lexpG s t n 0 = s := by simp [lexpG]
lemma lexpG_top (s t : ℝ) (n j : ℕ) (hj : 2 ^ n ≤ j) : lexpG s t n j = t := by
  unfold lexpG
  rw [min_eq_right hj]
  push_cast
  field_simp
  ring
lemma lexpG_step {s t : ℝ} (hst : s ≤ t) (n j : ℕ) :
    lexpG s t n (j + 1) - lexpG s t n j ≤ (t - s) / 2 ^ n := by
  unfold lexpG
  have h2 : (0:ℝ) < 2 ^ n := by positivity
  have : ((min (j + 1) (2 ^ n) : ℕ) : ℝ) ≤ ((min j (2 ^ n) : ℕ) : ℝ) + 1 := by
    have : min (j + 1) (2 ^ n) ≤ min j (2 ^ n) + 1 := by omega
    exact_mod_cast this
  rw [← sub_nonneg]
  have e : (t - s) / 2 ^ n - (s + ((min (j + 1) (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n -
      (s + ((min j (2 ^ n) : ℕ) : ℝ) * (t - s) / 2 ^ n)) =
      (((min j (2 ^ n) : ℕ) : ℝ) + 1 - ((min (j + 1) (2 ^ n) : ℕ) : ℝ)) * (t - s) / 2 ^ n := by
    ring
  rw [e]
  apply div_nonneg _ h2.le
  exact mul_nonneg (by linarith) (by linarith)
namespace MD
variable {T : ℝ} {𝓕 : Filtration (Set.Icc (0 : ℝ) T) mΩ} {Q : Measure Ω}
open Classical in
noncomputable def lexpIdx (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  Nat.find (⟨2 ^ n, Or.inl le_rfl⟩ :
    ∃ j : ℕ, 2 ^ n ≤ j ∨ K < |D.lexpX1 s (lexpG s t n j) ω|)
noncomputable def lexpRho (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  lexpG s t n (D.lexpIdx s t K n ω)
noncomputable def lexpSig (D : MD T 𝓕 Q) (s t K : ℝ) (ω : Ω) : ℝ := ⨅ n, D.lexpRho s t K n ω
lemma lexpIdx_le (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) : D.lexpIdx s t K n ω ≤ 2 ^ n := by
  classical
  unfold lexpIdx
  exact Nat.find_min' _ (Or.inl le_rfl)
lemma lexpIdx_lt (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) (j : ℕ)
    (hj : j < D.lexpIdx s t K n ω) :
    j < 2 ^ n ∧ |D.lexpX1 s (lexpG s t n j) ω| ≤ K := by
  classical
  unfold lexpIdx at hj
  have := Nat.find_min _ hj
  push Not at this
  exact this
lemma lexpIdx_lt_iff (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) (j : ℕ) :
    j < D.lexpIdx s t K n ω ↔ ∀ i ≤ j, i < 2 ^ n ∧ |D.lexpX1 s (lexpG s t n i) ω| ≤ K := by
  classical
  unfold lexpIdx
  rw [Nat.lt_find_iff]
  constructor
  · intro h i hi
    have := h i hi
    push Not at this
    exact this
  · intro h i hi
    have := h i hi
    push Not
    exact this
lemma lexpIdx_succ_le (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) :
    D.lexpIdx s t K (n + 1) ω ≤ 2 * D.lexpIdx s t K n ω := by
  classical
  have h := Nat.find_spec (⟨2 ^ n, Or.inl le_rfl⟩ :
    ∃ j : ℕ, 2 ^ n ≤ j ∨ K < |D.lexpX1 s (lexpG s t n j) ω|)
  have hdef : D.lexpIdx s t K n ω = Nat.find (⟨2 ^ n, Or.inl le_rfl⟩ :
    ∃ j : ℕ, 2 ^ n ≤ j ∨ K < |D.lexpX1 s (lexpG s t n j) ω|) := rfl
  rw [← hdef] at h
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = D.lexpIdx s t K n ω := ⟨_, rfl⟩
  rw [← hj0] at h ⊢
  have key : 2 ^ (n + 1) ≤ 2 * j0 ∨ K < |D.lexpX1 s (lexpG s t (n + 1) (2 * j0)) ω| := by
    rcases h with h | h
    · left; rw [pow_succ]; omega
    · right
      have := lexpG_refine s t n 1 j0
      rw [pow_one] at this
      rw [mul_comm, this]
      exact h
  unfold lexpIdx
  exact Nat.find_min' _ key
variable (D : MD T 𝓕 Q) {s t : ℝ} (K : ℝ)
lemma lexpRho_mem (hst : s ≤ t) (n : ℕ) (ω : Ω) :
    s ≤ D.lexpRho s t K n ω ∧ D.lexpRho s t K n ω ≤ t := lexpG_mem hst _ _
lemma lexpRho_anti (hst : s ≤ t) (ω : Ω) : Antitone (fun n => D.lexpRho s t K n ω) := by
  apply antitone_nat_of_succ_le
  intro n
  unfold lexpRho
  calc lexpG s t (n + 1) (D.lexpIdx s t K (n + 1) ω)
      ≤ lexpG s t (n + 1) (D.lexpIdx s t K n ω * 2 ^ 1) := by
        apply lexpG_mono hst; rw [pow_one, mul_comm]; exact D.lexpIdx_succ_le s t K n ω
    _ = lexpG s t n (D.lexpIdx s t K n ω) := lexpG_refine s t n 1 _
lemma lexpRho_bdd (hst : s ≤ t) (ω : Ω) : BddBelow (Set.range fun n => D.lexpRho s t K n ω) :=
  ⟨s, by rintro _ ⟨n, rfl⟩; exact (D.lexpRho_mem K hst n ω).1⟩
lemma lexpSig_le (hst : s ≤ t) (n : ℕ) (ω : Ω) : D.lexpSig s t K ω ≤ D.lexpRho s t K n ω :=
  ciInf_le (D.lexpRho_bdd K hst ω) n
lemma lexpSig_mem (hst : s ≤ t) (ω : Ω) : s ≤ D.lexpSig s t K ω ∧ D.lexpSig s t K ω ≤ t :=
  ⟨le_ciInf fun n => (D.lexpRho_mem K hst n ω).1,
    (D.lexpSig_le K hst 0 ω).trans (D.lexpRho_mem K hst 0 ω).2⟩
lemma lexpRho_tendsto (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n => D.lexpRho s t K n ω) atTop (𝓝 (D.lexpSig s t K ω)) :=
  tendsto_atTop_ciInf (D.lexpRho_anti K hst ω) (D.lexpRho_bdd K hst ω)
lemma lexp_bound_lt (hst : s ≤ t) (ω : Ω) (y : ℝ) (hsy : s ≤ y) (hy : y < D.lexpSig s t K ω) :
    |D.lexpX1 s y ω| ≤ K := by
  have hyt : y < t := lt_of_lt_of_le hy (D.lexpSig_mem K hst ω).2
  have hts : 0 < t - s := by linarith
  set j : ℕ → ℕ := fun n => ⌊(y - s) * 2 ^ n / (t - s)⌋₊ with hj
  have hjle : ∀ n, (j n : ℝ) ≤ (y - s) * 2 ^ n / (t - s) := fun n =>
    Nat.floor_le (by positivity)
  have hjgt : ∀ n, (y - s) * 2 ^ n / (t - s) - 1 < (j n : ℝ) := fun n => Nat.sub_one_lt_floor _
  have hj2 : ∀ n, j n ≤ 2 ^ n := by
    intro n
    have : (j n : ℝ) ≤ 2 ^ n := by
      refine (hjle n).trans ?_
      rw [div_le_iff₀ hts]
      have : (0:ℝ) < 2 ^ n := by positivity
      nlinarith
    exact_mod_cast this
  have hg : ∀ n, lexpG s t n (j n) = s + (j n : ℝ) * (t - s) / 2 ^ n := by
    intro n; unfold lexpG; rw [min_eq_left (hj2 n)]
  have hgle : ∀ n, lexpG s t n (j n) ≤ y := by
    intro n
    rw [hg n]
    have h2 : (0:ℝ) < 2 ^ n := by positivity
    have := hjle n
    rw [le_div_iff₀ hts] at this
    have : (j n : ℝ) * (t - s) / 2 ^ n ≤ y - s := by
      rw [div_le_iff₀ h2]; linarith
    linarith
  have hgge : ∀ n, y - (t - s) / 2 ^ n ≤ lexpG s t n (j n) := by
    intro n
    rw [hg n]
    have h2 : (0:ℝ) < 2 ^ n := by positivity
    have := hjgt n
    have e : ((y - s) * 2 ^ n / (t - s) - 1) * (t - s) / 2 ^ n = y - s - (t - s) / 2 ^ n := by
      field_simp
    have : ((y - s) * 2 ^ n / (t - s) - 1) * (t - s) / 2 ^ n ≤ (j n : ℝ) * (t - s) / 2 ^ n := by
      apply div_le_div_of_nonneg_right _ h2.le
      exact mul_le_mul_of_nonneg_right this.le hts.le
    linarith
  have hconv : Tendsto (fun n => lexpG s t n (j n)) atTop (𝓝 y) := by
    have h0 : Tendsto (fun n : ℕ => y - (t - s) / 2 ^ n) atTop (𝓝 y) := by
      have : Tendsto (fun n : ℕ => (t - s) / 2 ^ n) atTop (𝓝 0) := by
        have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
        have := this.const_mul (t - s)
        simpa [div_eq_mul_inv, one_div, inv_pow] using this
      simpa using (tendsto_const_nhds (x := y)).sub this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds hgge hgle
  have hK : ∀ n, |D.lexpX1 s (lexpG s t n (j n)) ω| ≤ K := by
    intro n
    have hlt : j n < D.lexpIdx s t K n ω := by
      by_contra hcon
      push Not at hcon
      have h1 := lexpG_mono hst n hcon
      have h2 := D.lexpSig_le K hst n ω
      unfold lexpRho at h2
      linarith [hgle n]
    exact (D.lexpIdx_lt s t K n ω _ hlt).2
  have hc := ((continuous_abs.comp (D.lexp_X1_cont s ω)).tendsto y).comp hconv
  exact le_of_tendsto' hc hK
lemma lexp_bound (hst : s ≤ t) (hK : 0 ≤ K) (ω : Ω) (v : ℝ) (hsv : s ≤ v) :
    |D.lexpX1 s (min v (D.lexpSig s t K ω)) ω| ≤ K := by
  have hsσ := (D.lexpSig_mem K hst ω).1
  have hw : s ≤ min v (D.lexpSig s t K ω) := le_min hsv hsσ
  rcases lt_or_eq_of_le (min_le_right v (D.lexpSig s t K ω)) with h | h
  · exact D.lexp_bound_lt K hst ω _ hw h
  · rw [h]
    rcases eq_or_lt_of_le hsσ with h' | h'
    · rw [← h', lexp_X1_self]; simpa using hK
    · have hcl : Set.Icc s (D.lexpSig s t K ω) ⊆ {y | |D.lexpX1 s y ω| ≤ K} := by
        rw [← closure_Ico h'.ne]
        apply closure_minimal
        · intro y hy; exact D.lexp_bound_lt K hst ω y hy.1 hy.2
        · exact isClosed_le (continuous_abs.comp (D.lexp_X1_cont s ω)) continuous_const
      exact hcl ⟨hsσ, le_rfl⟩
structure lexpPM (D : MD T 𝓕 Q) (s t : ℝ) (X : ℝ → Ω → ℝ) : Prop where
  meas : ∀ v, s ≤ v → v ≤ t → StronglyMeasurable[𝓕 (D.pr v)] (X v)
  integ : ∀ v, s ≤ v → v ≤ t → Integrable (X v) Q
  cont : ∀ ω, Continuous (fun v => X v ω)
  mart : ∀ u v, s ≤ u → u ≤ v → v ≤ t → ∀ W : Ω → ℝ, StronglyMeasurable[𝓕 (D.pr u)] W →
    (∃ C, ∀ ω, |W ω| ≤ C) → ∫ ω, W ω * (X v ω - X u ω) ∂Q = 0
lemma lexp_X1_meas {v : ℝ} (hsv : s ≤ v) : StronglyMeasurable[𝓕 (D.pr v)] (D.lexpX1 s v) := by
  unfold lexpX1
  exact (D.mart.1 (D.pr v)).sub ((D.mart.1 (D.pr s)).mono (𝓕.mono (D.lexp_pr_mono hsv)))
lemma lexpIdx_lt_meas (hst : s ≤ t) (n j : ℕ) :
    MeasurableSet[𝓕 (D.pr (lexpG s t n j))] {ω | j < D.lexpIdx s t K n ω} := by
  have e : {ω | j < D.lexpIdx s t K n ω} =
      ⋂ i, ⋂ (_ : i ≤ j), {ω | i < 2 ^ n ∧ |D.lexpX1 s (lexpG s t n i) ω| ≤ K} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact D.lexpIdx_lt_iff s t K n ω j
  rw [e]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => ?_
  by_cases h2 : i < 2 ^ n
  · simp only [h2, true_and]
    have hle : 𝓕 (D.pr (lexpG s t n i)) ≤ 𝓕 (D.pr (lexpG s t n j)) :=
      𝓕.mono (D.lexp_pr_mono (lexpG_mono hst n hi))
    have hm : Measurable[𝓕 (D.pr (lexpG s t n i))] (fun ω => |D.lexpX1 s (lexpG s t n i) ω|) :=
      continuous_abs.measurable.comp (D.lexp_X1_meas (lexpG_mem hst n i).1).measurable
    exact hle _ (measurableSet_le hm measurable_const)
  · simp [h2]
lemma lexpIdx_ge_meas (hst : s ≤ t) (n j : ℕ) :
    MeasurableSet[𝓕 (D.pr (lexpG s t n j))] {ω | j ≤ D.lexpIdx s t K n ω} := by
  rcases j with _ | j
  · simp
  · have := D.lexpIdx_lt_meas K hst n j
    have hle : 𝓕 (D.pr (lexpG s t n j)) ≤ 𝓕 (D.pr (lexpG s t n (j + 1))) :=
      𝓕.mono (D.lexp_pr_mono (lexpG_mono hst n (Nat.le_succ j)))
    have e : {ω | j + 1 ≤ D.lexpIdx s t K n ω} = {ω | j < D.lexpIdx s t K n ω} := by
      ext ω; simp [Nat.succ_le_iff]
    rw [e]; exact hle _ this
lemma lexp_telesc (f : ℕ → ℝ) (ι a b : ℕ) (hab : a ≤ b) :
    f (min b ι) - f (min a ι) = ∑ j ∈ Finset.Ico a b, if j < ι then f (j + 1) - f j else 0 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ← ih]
    by_cases h : b < ι
    · rw [if_pos h, min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]; ring
    · rw [if_neg h]; push Not at h
      rw [min_eq_right h, min_eq_right (h.trans (Nat.le_succ b))]; ring
lemma lexp_stop_fin [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t)
    (n a b : ℕ) (hab : a ≤ b) (W : Ω → ℝ)
    (hW : StronglyMeasurable[𝓕 (D.pr (lexpG s t n a))] W) (hWb : ∃ C, ∀ ω, |W ω| ≤ C) :
    ∫ ω, W ω * (X (lexpG s t n (min b (D.lexpIdx s t K n ω))) ω -
      X (lexpG s t n (min a (D.lexpIdx s t K n ω))) ω) ∂Q = 0 := by
  obtain ⟨C, hC⟩ := hWb
  have hpt : ∀ ω, W ω * (X (lexpG s t n (min b (D.lexpIdx s t K n ω))) ω -
      X (lexpG s t n (min a (D.lexpIdx s t K n ω))) ω) =
      ∑ j ∈ Finset.Ico a b, (if j < D.lexpIdx s t K n ω then W ω else 0) *
        (X (lexpG s t n (j + 1)) ω - X (lexpG s t n j) ω) := by
    intro ω
    rw [lexp_telesc (fun j => X (lexpG s t n j) ω) _ a b hab, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  simp_rw [hpt]
  have hWj : ∀ j ∈ Finset.Ico a b, StronglyMeasurable[𝓕 (D.pr (lexpG s t n j))]
      (fun ω => if j < D.lexpIdx s t K n ω then W ω else 0) := by
    intro j hj
    have hle : 𝓕 (D.pr (lexpG s t n a)) ≤ 𝓕 (D.pr (lexpG s t n j)) :=
      𝓕.mono (D.lexp_pr_mono (lexpG_mono hst n (Finset.mem_Ico.1 hj).1))
    exact ((hW.mono hle).measurable.ite (D.lexpIdx_lt_meas K hst n j)
      measurable_const).stronglyMeasurable
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun j hj => ?_
    have hm := lexpG_mem hst n j
    have hm1 := lexpG_mem hst n (j + 1)
    exact hX.mart _ _ hm.1 (lexpG_mono hst n (Nat.le_succ j)) hm1.2 _ (hWj j hj)
      ⟨|C|, fun ω => by split_ifs <;> simp [(hC ω).trans (le_abs_self C)]⟩
  · intro j hj
    have hm := lexpG_mem hst n j
    have hm1 := lexpG_mem hst n (j + 1)
    refine Integrable.bdd_mul (c := |C|) ((hX.integ _ hm1.1 hm1.2).sub (hX.integ _ hm.1 hm.2))
      ((hWj j hj).mono (𝓕.le _)).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    split_ifs <;> simp [Real.norm_eq_abs, (hC ω).trans (le_abs_self C)]
noncomputable def lexpStopV (D : MD T 𝓕 Q) (s t K : ℝ) (X : ℝ → Ω → ℝ) (n a : ℕ) (ω : Ω) : ℝ :=
  X (lexpG s t n (min a (D.lexpIdx s t K n ω))) ω
lemma lexp_minIdx_meas (hst : s ≤ t) (n a j : ℕ) (hj : j ≤ a) :
    MeasurableSet[𝓕 (D.pr (lexpG s t n j))] {ω | min a (D.lexpIdx s t K n ω) = j} := by
  rcases lt_or_eq_of_le hj with hj | rfl
  · have e : {ω | min a (D.lexpIdx s t K n ω) = j} =
        {ω | j ≤ D.lexpIdx s t K n ω} ∩ {ω | j < D.lexpIdx s t K n ω}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt]; omega
    rw [e]
    exact (D.lexpIdx_ge_meas K hst n j).inter (D.lexpIdx_lt_meas K hst n j).compl
  · have e : {ω | min j (D.lexpIdx s t K n ω) = j} = {ω | j ≤ D.lexpIdx s t K n ω} := by
      ext ω; simp only [Set.mem_ofPred_eq]; omega
    rw [e]
    exact D.lexpIdx_ge_meas K hst n j
lemma lexpStopV_meas {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t) (n a : ℕ) :
    StronglyMeasurable[𝓕 (D.pr (lexpG s t n a))] (D.lexpStopV s t K X n a) := by
  classical
  have e : D.lexpStopV s t K X n a = fun ω => ∑ j ∈ Finset.range (a + 1),
      if min a (D.lexpIdx s t K n ω) = j then X (lexpG s t n j) ω else 0 := by
    funext ω
    rw [Finset.sum_ite_eq]
    simp [lexpStopV, Nat.lt_succ_of_le (min_le_left _ _)]
  rw [e]
  refine Measurable.stronglyMeasurable (Finset.measurable_fun_sum _ fun j hj => ?_)
  have hja : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hle : 𝓕 (D.pr (lexpG s t n j)) ≤ 𝓕 (D.pr (lexpG s t n a)) :=
    𝓕.mono (D.lexp_pr_mono (lexpG_mono hst n hja))
  exact Measurable.ite (hle _ (D.lexp_minIdx_meas K hst n a j hja))
    ((hX.meas _ (lexpG_mem hst n j).1 (lexpG_mem hst n j).2).measurable.mono hle le_rfl)
    measurable_const
lemma lexp_ui_est [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t)
    (n a : ℕ) (R : ℝ) :
    ∫ ω, {ω | R ≤ |D.lexpStopV s t K X n a ω|}.indicator
        (fun ω => |D.lexpStopV s t K X n a ω|) ω ∂Q ≤
      ∫ ω, {ω | R ≤ |D.lexpStopV s t K X n a ω|}.indicator
        (fun ω => |X (lexpG s t n a) ω|) ω ∂Q := by
  classical
  set Y := D.lexpStopV s t K X n a with hY
  let V : ℕ → Ω → ℝ := fun j ω =>
    if min a (D.lexpIdx s t K n ω) = j ∧ R ≤ |X (lexpG s t n j) ω| then
      (if 0 ≤ X (lexpG s t n j) ω then 1 else -1) else 0
  have hVb : ∀ j ω, |V j ω| ≤ 1 := by
    intro j ω; simp only [V]; split_ifs <;> simp
  have hVmeas : ∀ j ∈ Finset.range (a + 1), StronglyMeasurable[𝓕 (D.pr (lexpG s t n j))] (V j) := by
    intro j hj
    have hja : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hXm := (hX.meas _ (lexpG_mem hst n j).1 (lexpG_mem hst n j).2).measurable
    have h1 : MeasurableSet[𝓕 (D.pr (lexpG s t n j))]
        {ω | min a (D.lexpIdx s t K n ω) = j ∧ R ≤ |X (lexpG s t n j) ω|} :=
      (D.lexp_minIdx_meas K hst n a j hja).inter
        (measurableSet_le measurable_const (continuous_abs.measurable.comp hXm))
    have h2 : MeasurableSet[𝓕 (D.pr (lexpG s t n j))] {ω | 0 ≤ X (lexpG s t n j) ω} :=
      measurableSet_le measurable_const hXm
    exact (Measurable.ite h1 (Measurable.ite h2 measurable_const measurable_const)
      measurable_const).stronglyMeasurable
  have hpt1 : ∀ ω, {ω | R ≤ |Y ω|}.indicator (fun ω => |Y ω|) ω =
      ∑ j ∈ Finset.range (a + 1), V j ω * X (lexpG s t n j) ω := by
    intro ω
    have hj0 : min a (D.lexpIdx s t K n ω) ∈ Finset.range (a + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_left _ _))
    rw [Finset.sum_eq_single_of_mem _ hj0]
    · simp only [V, Y, lexpStopV, Set.indicator, Set.mem_ofPred_eq, true_and]
      split_ifs with h1 h2 <;> first | rfl | (simp [abs_of_nonneg, *]) |
        (rw [abs_of_neg (by linarith)]; ring) | skip
      all_goals first | linarith | simp_all
    · intro j _ hj; simp only [V]; rw [if_neg (fun h => hj h.1.symm)]; ring
  have hpt2 : ∀ ω, ∑ j ∈ Finset.range (a + 1), V j ω * X (lexpG s t n a) ω ≤
      {ω | R ≤ |Y ω|}.indicator (fun ω => |X (lexpG s t n a) ω|) ω := by
    intro ω
    have hj0 : min a (D.lexpIdx s t K n ω) ∈ Finset.range (a + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_left _ _))
    rw [Finset.sum_eq_single_of_mem _ hj0]
    · simp only [V, Y, lexpStopV, Set.indicator, Set.mem_ofPred_eq, true_and]
      split_ifs <;> first | (simp; done) | skip
      all_goals first
        | (rw [one_mul]; exact le_abs_self _)
        | (rw [neg_one_mul]; exact neg_le_abs _)
        | simp_all
        | (simp; positivity)
    · intro j _ hj; simp only [V]; rw [if_neg (fun h => hj h.1.symm)]; ring
  have hint_a := hX.integ _ (lexpG_mem hst n a).1 (lexpG_mem hst n a).2
  have hintV : ∀ j ∈ Finset.range (a + 1), Integrable (fun ω => V j ω * X (lexpG s t n j) ω) Q := by
    intro j hj
    exact Integrable.bdd_mul (c := 1) (hX.integ _ (lexpG_mem hst n j).1 (lexpG_mem hst n j).2)
      ((hVmeas j hj).mono (𝓕.le _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hVb j ω)
  have hintVa : ∀ j ∈ Finset.range (a + 1), Integrable (fun ω => V j ω * X (lexpG s t n a) ω) Q := by
    intro j hj
    exact Integrable.bdd_mul (c := 1) hint_a
      ((hVmeas j hj).mono (𝓕.le _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hVb j ω)
  calc ∫ ω, {ω | R ≤ |Y ω|}.indicator (fun ω => |Y ω|) ω ∂Q
      = ∑ j ∈ Finset.range (a + 1), ∫ ω, V j ω * X (lexpG s t n j) ω ∂Q := by
        simp_rw [hpt1]; exact integral_finsetSum _ hintV
    _ = ∑ j ∈ Finset.range (a + 1), ∫ ω, V j ω * X (lexpG s t n a) ω ∂Q := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have := hX.mart _ _ (lexpG_mem hst n j).1 (lexpG_mono hst n hja) (lexpG_mem hst n a).2
          (V j) (hVmeas j hj) ⟨1, hVb j⟩
        have h2 : ∫ ω, V j ω * (X (lexpG s t n a) ω - X (lexpG s t n j) ω) ∂Q =
            ∫ ω, V j ω * X (lexpG s t n a) ω ∂Q - ∫ ω, V j ω * X (lexpG s t n j) ω ∂Q := by
          rw [← integral_sub (hintVa j hj) (hintV j hj)]
          congr 1; funext ω; ring
        linarith
    _ = ∫ ω, ∑ j ∈ Finset.range (a + 1), V j ω * X (lexpG s t n a) ω ∂Q :=
        (integral_finsetSum _ hintVa).symm
    _ ≤ _ := by
        refine integral_mono (integrable_finsetSum _ hintVa) ?_ hpt2
        refine (hint_a.abs.indicator ?_)
        exact measurableSet_le measurable_const (continuous_abs.measurable.comp
          ((D.lexpStopV_meas K hX hst n a).mono (𝓕.le _)).measurable)
lemma lexpStopV_eq (hst : s ≤ t) (X : ℝ → Ω → ℝ) (n a k : ℕ) (ω : Ω) :
    D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω =
      X (min (lexpG s t n a) (D.lexpRho s t K (n + k) ω)) ω := by
  unfold lexpStopV lexpRho
  rw [(lexpG_mono hst (n + k)).map_min, lexpG_refine]
lemma lexpStopV_tendsto (hst : s ≤ t) {X : ℝ → Ω → ℝ} (hXc : ∀ ω, Continuous (fun v => X v ω))
    (n a : ℕ) (ω : Ω) :
    Tendsto (fun k => D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω) atTop
      (𝓝 (X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω)) := by
  simp_rw [D.lexpStopV_eq K hst X n a]
  have h1 : Tendsto (fun k => D.lexpRho s t K (n + k) ω) atTop (𝓝 (D.lexpSig s t K ω)) := by
    have := (D.lexpRho_tendsto K hst ω).comp (tendsto_add_atTop_nat n)
    simpa [Function.comp_def, add_comm] using this
  exact ((hXc ω).tendsto _).comp ((tendsto_const_nhds.min h1))
lemma lexpStopSig_meas {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t) (n a : ℕ) :
    StronglyMeasurable[𝓕 (D.pr (lexpG s t n a))]
      (fun ω => X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω) := by
  have hm : ∀ k, Measurable[𝓕 (D.pr (lexpG s t n a))] (D.lexpStopV s t K X (n + k) (a * 2 ^ k)) := by
    intro k
    have := D.lexpStopV_meas K hX hst (n + k) (a * 2 ^ k)
    rw [lexpG_refine] at this
    exact this.measurable
  exact stronglyMeasurable_of_tendsto (m := 𝓕 (D.pr (lexpG s t n a))) atTop
    (fun k => (hm k).stronglyMeasurable)
    (tendsto_pi_nhds.2 fun ω => D.lexpStopV_tendsto K hst hX.cont n a ω)
lemma lexpStopV_integrable [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t)
    (n a : ℕ) : Integrable (D.lexpStopV s t K X n a) Q := by
  classical
  have e : D.lexpStopV s t K X n a = fun ω => ∑ j ∈ Finset.range (a + 1),
      if min a (D.lexpIdx s t K n ω) = j then X (lexpG s t n j) ω else 0 := by
    funext ω
    rw [Finset.sum_ite_eq]
    simp [lexpStopV, Nat.lt_succ_of_le (min_le_left _ _)]
  rw [e]
  refine integrable_finsetSum _ fun j hj => ?_
  have hja : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hset := (𝓕.le _) _ (D.lexp_minIdx_meas K hst n a j hja)
  have := (hX.integ _ (lexpG_mem hst n j).1 (lexpG_mem hst n j).2).indicator hset
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp [Set.indicator_apply]
lemma lexp_enorm_ind (E : Set Ω) (f : Ω → ℝ) (ω : Ω) :
    ‖E.indicator f ω‖ₑ = ENNReal.ofReal (E.indicator (fun ω => |f ω|) ω) := by
  by_cases h : ω ∈ E <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, h,
    Real.enorm_eq_ofReal_abs]
lemma lexp_ui_est' [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t)
    (n a : ℕ) (R : ℝ) :
    ∫⁻ ω, ‖{ω | R ≤ |D.lexpStopV s t K X n a ω|}.indicator (D.lexpStopV s t K X n a) ω‖ₑ ∂Q ≤
      ∫⁻ ω, ‖{ω | R ≤ |D.lexpStopV s t K X n a ω|}.indicator (X (lexpG s t n a)) ω‖ₑ ∂Q := by
  have hE : MeasurableSet {ω | R ≤ |D.lexpStopV s t K X n a ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((D.lexpStopV_meas K hX hst n a).mono (𝓕.le _)).measurable)
  simp_rw [lexp_enorm_ind]
  have h1 := (D.lexpStopV_integrable K hX hst n a).abs.indicator hE
  have h2 := (hX.integ _ (lexpG_mem hst n a).1 (lexpG_mem hst n a).2).abs.indicator hE
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (Filter.Eventually.of_forall fun ω => by
      simp only [Pi.zero_apply]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _),
    ← ofReal_integral_eq_lintegral_ofReal h2 (Filter.Eventually.of_forall fun ω => by
      simp only [Pi.zero_apply]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal (D.lexp_ui_est K hX hst n a R)
lemma lexpStopSig_integrable [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X)
    (hst : s ≤ t) (n a : ℕ) :
    Integrable (fun ω => X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω) Q := by
  set Y : ℕ → Ω → ℝ := fun k => D.lexpStopV s t K X (n + k) (a * 2 ^ k) with hY
  set g : Ω → ℝ := fun ω => X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω with hg
  set Xa := X (lexpG s t n a) with hXa
  have hXa_int : Integrable Xa Q := hX.integ _ (lexpG_mem hst n a).1 (lexpG_mem hst n a).2
  have hXa_eq : ∀ k, X (lexpG s t (n + k) (a * 2 ^ k)) = Xa := fun k => by rw [lexpG_refine]
  have hYm : ∀ k, StronglyMeasurable (Y k) := fun k =>
    (D.lexpStopV_meas K hX hst (n + k) (a * 2 ^ k)).mono (𝓕.le _)
  have hgm : StronglyMeasurable g := (D.lexpStopSig_meas K hX hst n a).mono (𝓕.le _)
  have hlim : ∀ ω, Tendsto (fun k => Y k ω) atTop (𝓝 (g ω)) :=
    fun ω => D.lexpStopV_tendsto K hst hX.cont n a ω
  have hbd : ∀ k, ∫⁻ ω, ‖Y k ω‖ₑ ∂Q ≤ ∫⁻ ω, ‖Xa ω‖ₑ ∂Q := by
    intro k
    have := D.lexp_ui_est' K hX hst (n + k) (a * 2 ^ k) 0
    have e1 : {ω | (0:ℝ) ≤ |D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω|} = Set.univ := by
      ext ω; simp
    rw [e1, Set.indicator_univ, Set.indicator_univ, hXa_eq] at this
    exact this
  refine ⟨hgm.aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt ?_ hXa_int.2
  calc ∫⁻ ω, ‖g ω‖ₑ ∂Q = ∫⁻ ω, liminf (fun k => ‖Y k ω‖ₑ) atTop ∂Q := by
        refine lintegral_congr fun ω => ?_
        exact ((continuous_enorm.tendsto _).comp (hlim ω)).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ ω, ‖Y k ω‖ₑ ∂Q) atTop :=
        lintegral_liminf_le fun k => (hYm k).measurable.enorm
    _ ≤ ∫⁻ ω, ‖Xa ω‖ₑ ∂Q :=
        liminf_le_of_frequently_le' (Filter.Frequently.of_forall hbd)
lemma lexpStop_L1 [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t)
    (n a : ℕ) :
    Tendsto (fun k => ∫⁻ ω, ‖D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω -
      X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω‖ₑ ∂Q) atTop (𝓝 0) := by
  set Y : ℕ → Ω → ℝ := fun k => D.lexpStopV s t K X (n + k) (a * 2 ^ k) with hY
  set g : Ω → ℝ := fun ω => X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω with hg
  set Xa := X (lexpG s t n a) with hXa
  have hXa_int : Integrable Xa Q := hX.integ _ (lexpG_mem hst n a).1 (lexpG_mem hst n a).2
  have hXa_eq : ∀ k, X (lexpG s t (n + k) (a * 2 ^ k)) = Xa := fun k => by rw [lexpG_refine]
  have hYm : ∀ k, StronglyMeasurable (Y k) := fun k =>
    (D.lexpStopV_meas K hX hst (n + k) (a * 2 ^ k)).mono (𝓕.le _)
  have hgm : StronglyMeasurable g := (D.lexpStopSig_meas K hX hst n a).mono (𝓕.le _)
  have hlim : ∀ ω, Tendsto (fun k => Y k ω) atTop (𝓝 (g ω)) :=
    fun ω => D.lexpStopV_tendsto K hst hX.cont n a ω
  have hbd : ∀ k, ∫⁻ ω, ‖Y k ω‖ₑ ∂Q ≤ ∫⁻ ω, ‖Xa ω‖ₑ ∂Q := by
    intro k
    have := D.lexp_ui_est' K hX hst (n + k) (a * 2 ^ k) 0
    have e1 : {ω | (0:ℝ) ≤ |D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω|} = Set.univ := by
      ext ω; simp
    rw [e1, Set.indicator_univ, Set.indicator_univ, hXa_eq] at this
    exact this
  have hXa_fin : ∫⁻ ω, ‖Xa ω‖ₑ ∂Q < ⊤ := hXa_int.2
  have hgL1 : MemLp g 1 Q := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine lt_of_le_of_lt ?_ hXa_fin
    calc ∫⁻ ω, ‖g ω‖ₑ ∂Q = ∫⁻ ω, liminf (fun k => ‖Y k ω‖ₑ) atTop ∂Q := by
          refine lintegral_congr fun ω => ?_
          exact ((continuous_enorm.tendsto _).comp (hlim ω)).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ ω, ‖Y k ω‖ₑ ∂Q) atTop :=
          lintegral_liminf_le fun k => (hYm k).measurable.enorm
      _ ≤ ∫⁻ ω, ‖Xa ω‖ₑ ∂Q :=
          liminf_le_of_frequently_le' (Filter.Frequently.of_forall hbd)
  have hui : UnifIntegrable Y 1 Q := by
    refine unifIntegrable_of le_rfl ENNReal.one_ne_top (fun k => (hYm k).aestronglyMeasurable) ?_
    intro ε hε
    obtain ⟨δ, hδ, hδE⟩ := (memLp_one_iff_integrable.2 hXa_int).eLpNorm_indicator_le le_rfl
      ENNReal.one_ne_top hε
    set I0 := (∫⁻ ω, ‖Xa ω‖ₑ ∂Q).toReal
    refine ⟨Real.toNNReal (I0 / δ + 1), fun k => ?_⟩
    set C := Real.toNNReal (I0 / δ + 1)
    have hCpos : (0:ℝ) < C := by
      simp only [C, Real.coe_toNNReal']
      exact lt_max_of_lt_left (by positivity)
    have hset : {x | C ≤ ‖Y k x‖₊} = {x | (C:ℝ) ≤ |Y k x|} := by
      ext x; simp [← NNReal.coe_le_coe]
    rw [hset, eLpNorm_one_eq_lintegral_enorm]
    refine le_trans (D.lexp_ui_est' K hX hst (n + k) (a * 2 ^ k) C) ?_
    rw [hXa_eq, ← eLpNorm_one_eq_lintegral_enorm]
    refine hδE _ (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hYm k).measurable)) ?_
    have hmk := mul_meas_ge_le_lintegral₀ (μ := Q) ((hYm k).measurable.enorm.aemeasurable)
      (ENNReal.ofReal C)
    have hset2 : {x | ENNReal.ofReal C ≤ ‖Y k x‖ₑ} = {x | (C:ℝ) ≤ |Y k x|} := by
      ext x
      simp only [Set.mem_ofPred_eq, Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
    rw [hset2] at hmk
    have h3 : ENNReal.ofReal C * Q {x | (C:ℝ) ≤ |Y k x|} ≤ ENNReal.ofReal I0 := by
      refine hmk.trans ((hbd k).trans ?_)
      rw [ENNReal.ofReal_toReal hXa_fin.ne]
    have hCI : I0 / δ < C := by
      simp only [C, Real.coe_toNNReal']
      exact lt_max_of_lt_left (by linarith)
    calc Q {x | (C:ℝ) ≤ |Y k x|}
        = (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Q {x | (C:ℝ) ≤ |Y k x|}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hCpos).ne' ENNReal.ofReal_ne_top,
            one_mul]
      _ ≤ (ENNReal.ofReal C)⁻¹ * ENNReal.ofReal I0 := by gcongr
      _ ≤ ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_inv_of_pos hCpos, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hI0 : 0 ≤ I0 := ENNReal.toReal_nonneg
          rw [div_lt_iff₀ hδ] at hCI
          rw [inv_mul_le_iff₀ hCpos]
          nlinarith
  have := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun k => (hYm k).aestronglyMeasurable) hgL1 hui (Filter.Eventually.of_forall hlim)
  simpa [eLpNorm_one_eq_lintegral_enorm] using this
lemma lexp_stop_sig [IsFiniteMeasure Q] {X : ℝ → Ω → ℝ} (hX : D.lexpPM s t X) (hst : s ≤ t)
    (n a b : ℕ) (hab : a ≤ b) (W : Ω → ℝ)
    (hW : StronglyMeasurable[𝓕 (D.pr (lexpG s t n a))] W) (hWb : ∃ C, ∀ ω, |W ω| ≤ C) :
    ∫ ω, W ω * (X (min (lexpG s t n b) (D.lexpSig s t K ω)) ω -
      X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω) ∂Q = 0 := by
  obtain ⟨C, hC⟩ := hWb
  have hWm : StronglyMeasurable W := hW.mono (𝓕.le _)
  have hconv : ∀ c : ℕ, Tendsto (fun k => ∫ ω, W ω * D.lexpStopV s t K X (n + k) (c * 2 ^ k) ω ∂Q)
      atTop (𝓝 (∫ ω, W ω * X (min (lexpG s t n c) (D.lexpSig s t K ω)) ω ∂Q)) := by
    intro c
    refine tendsto_integral_of_L1 _ (hWm.aestronglyMeasurable.mul
      ((D.lexpStopSig_meas K hX hst n c).mono (𝓕.le _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k => ?_) ?_
    · exact Integrable.bdd_mul (c := C) (D.lexpStopV_integrable K hX hst _ _)
        hWm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hC ω)
    · have h := (D.lexpStop_L1 K hX hst n c)
      have h2 := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.ofReal_ne_top (r := C)))
      rw [mul_zero] at h2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun k => zero_le)
        (fun k => ?_)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ω => ?_
      simp only [Pi.mul_apply]
      rw [← mul_sub, enorm_mul]
      gcongr
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hC ω)
  have hfin : ∀ k, ∫ ω, W ω * (D.lexpStopV s t K X (n + k) (b * 2 ^ k) ω -
      D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω) ∂Q = 0 := by
    intro k
    have := D.lexp_stop_fin K hX hst (n + k) (a * 2 ^ k) (b * 2 ^ k)
      (Nat.mul_le_mul_right _ hab) W (by rw [lexpG_refine]; exact hW) ⟨C, hC⟩
    exact this
  have hint : ∀ c k, Integrable (fun ω => W ω * D.lexpStopV s t K X (n + k) (c * 2 ^ k) ω) Q :=
    fun c k => Integrable.bdd_mul (c := C) (D.lexpStopV_integrable K hX hst _ _)
        hWm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hC ω)
  have hdiff : Tendsto (fun k => ∫ ω, W ω * D.lexpStopV s t K X (n + k) (b * 2 ^ k) ω ∂Q -
      ∫ ω, W ω * D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω ∂Q) atTop
      (𝓝 (∫ ω, W ω * X (min (lexpG s t n b) (D.lexpSig s t K ω)) ω ∂Q -
        ∫ ω, W ω * X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω ∂Q)) :=
    (hconv b).sub (hconv a)
  have h0 : ∀ k, ∫ ω, W ω * D.lexpStopV s t K X (n + k) (b * 2 ^ k) ω ∂Q -
      ∫ ω, W ω * D.lexpStopV s t K X (n + k) (a * 2 ^ k) ω ∂Q = 0 := by
    intro k
    rw [← integral_sub (hint b k) (hint a k), ← hfin k]
    congr 1; funext ω; ring
  simp_rw [h0] at hdiff
  have hlim := tendsto_nhds_unique hdiff tendsto_const_nhds
  have hib : Integrable (fun ω => W ω * X (min (lexpG s t n b) (D.lexpSig s t K ω)) ω) Q :=
    Integrable.bdd_mul (c := C) (D.lexpStopSig_integrable K hX hst n b)
        hWm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hC ω)
  have hia : Integrable (fun ω => W ω * X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω) Q :=
    Integrable.bdd_mul (c := C) (D.lexpStopSig_integrable K hX hst n a)
        hWm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact hC ω)
  rw [show (fun ω => W ω * (X (min (lexpG s t n b) (D.lexpSig s t K ω)) ω -
      X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω)) = fun ω =>
      W ω * X (min (lexpG s t n b) (D.lexpSig s t K ω)) ω -
      W ω * X (min (lexpG s t n a) (D.lexpSig s t K ω)) ω from by funext ω; ring,
    integral_sub hib hia]
  linarith
lemma lexp_pr_val {v : ℝ} (h0 : 0 ≤ v) (hT : v ≤ T) : ((D.pr v : Set.Icc (0:ℝ) T) : ℝ) = v := by
  simp [pr, Set.projIcc_of_mem _ (Set.mem_Icc.2 ⟨h0, hT⟩)]
lemma lexp_A_bd (v : Set.Icc (0:ℝ) T) (ω : Ω) : 0 ≤ D.A (v:ℝ) ω ∧ D.A (v:ℝ) ω ≤ D.S * T := by
  have h0 : D.A 0 ω = 0 := by simp [A]
  have h1 := D.lexp_A_mono ω v.2.1
  have h2 := D.lexp_A_lip ω v.2.1
  have hS : 0 ≤ D.S := (D.a_nonneg D.t0 ω).trans (D.a_le _ _)
  rw [h0] at h1 h2
  have h3 := mul_le_mul_of_nonneg_left v.2.2 hS
  constructor <;> linarith
lemma lexp_A_int [IsFiniteMeasure Q] (v : Set.Icc (0:ℝ) T) : Integrable (D.A (v:ℝ)) Q := by
  refine Integrable.of_bound ((D.lexp_A_meas v).mono (𝓕.le v)).aestronglyMeasurable (D.S * T)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (D.lexp_A_bd v ω).1]
  exact (D.lexp_A_bd v ω).2
lemma lexp_M_sq_int [IsFiniteMeasure Q] (v : Set.Icc (0:ℝ) T) :
    Integrable (fun ω => D.M v ω ^ 2) Q := by
  have h1 : Integrable (fun ω => D.M v ω ^ 2 - D.A (v:ℝ) ω) Q := D.mart2.integrable v
  refine (h1.add (D.lexp_A_int v)).congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  ring
lemma lexp_mul_int [IsFiniteMeasure Q] (W : Ω → ℝ) (hW : StronglyMeasurable W) (C : ℝ)
    (hC : ∀ ω, |W ω| ≤ C) (u v : Set.Icc (0:ℝ) T) :
    Integrable (fun ω => W ω * D.M u ω * D.M v ω) Q := by
  have hC0 : ∀ ω, |W ω| ≤ max C 0 := fun ω => (hC ω).trans (le_max_left _ _)
  refine Integrable.mono' (((D.lexp_M_sq_int u).add (D.lexp_M_sq_int v)).const_mul (max C 0))
    ((hW.mul ((D.mart.1 u).mono (𝓕.le u))).mul
      ((D.mart.1 v).mono (𝓕.le v))).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
  have h1 := hC0 ω
  have h2 : |D.M u ω| * |D.M v ω| ≤ D.M u ω ^ 2 + D.M v ω ^ 2 := by
    nlinarith [abs_nonneg (D.M u ω), abs_nonneg (D.M v ω), sq_abs (D.M u ω), sq_abs (D.M v ω)]
  calc |W ω| * |D.M u ω| * |D.M v ω| = |W ω| * (|D.M u ω| * |D.M v ω|) := by ring
    _ ≤ max C 0 * (D.M u ω ^ 2 + D.M v ω ^ 2) :=
        mul_le_mul h1 h2 (by positivity) (le_max_right _ _)
lemma lexp_X1_PM [IsFiniteMeasure Q] : D.lexpPM s t (D.lexpX1 s) where
  meas v hsv _ := D.lexp_X1_meas hsv
  integ v _ _ := (D.mart.integrable _).sub (D.mart.integrable _)
  cont ω := D.lexp_X1_cont s ω
  mart u v hsu huv hvt W hW hWb := by
    obtain ⟨C, hC⟩ := hWb
    have hWm : StronglyMeasurable W := hW.mono (𝓕.le _)
    have hi : ∀ w, Integrable (W * D.M w) Q := fun w =>
      Integrable.bdd_mul (c := C) (D.mart.integrable w) hWm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
    have h := lexp_mart_weight D.mart (D.lexp_pr_mono huv) hW (hi _)
    have e : (fun ω => W ω * (D.lexpX1 s v ω - D.lexpX1 s u ω)) =
        fun ω => (W * D.M (D.pr v)) ω - (W * D.M (D.pr u)) ω := by
      funext ω; simp only [lexpX1, Pi.mul_apply]; ring
    rw [e, integral_sub (hi _) (hi _), h, sub_self]
noncomputable def lexpX2 (D : MD T 𝓕 Q) (s v : ℝ) (ω : Ω) : ℝ :=
  D.lexpX1 s v ω ^ 2 - (D.A v ω - D.A s ω)
lemma lexp_X2_PM [IsFiniteMeasure Q] (hs0 : 0 ≤ s) (htT : t ≤ T) :
    D.lexpPM s t (D.lexpX2 s) where
  meas v hsv hvt := by
    have hv := D.lexp_pr_val (hs0.trans hsv) (hvt.trans htT)
    have hs := D.lexp_pr_val hs0 ((hsv.trans hvt).trans htT)
    have h1 : StronglyMeasurable[𝓕 (D.pr v)] (D.A v) := by
      have := D.lexp_A_meas (D.pr v); rwa [hv] at this
    have h2 : StronglyMeasurable[𝓕 (D.pr v)] (D.A s) := by
      have := D.lexp_A_meas (D.pr s); rw [hs] at this
      exact this.mono (𝓕.mono (D.lexp_pr_mono hsv))
    exact ((D.lexp_X1_meas hsv).pow 2).sub (h1.sub h2)
  integ v hsv hvt := by
    have hv := D.lexp_pr_val (hs0.trans hsv) (hvt.trans htT)
    have hs := D.lexp_pr_val hs0 ((hsv.trans hvt).trans htT)
    have hAv := D.lexp_A_int (D.pr v)
    have hAs := D.lexp_A_int (D.pr s)
    rw [hv] at hAv; rw [hs] at hAs
    have hX1 : Integrable (fun ω => D.lexpX1 s v ω ^ 2) Q := by
      refine Integrable.mono' (((D.lexp_M_sq_int (D.pr v)).add
        (D.lexp_M_sq_int (D.pr s))).const_mul 2)
        (((D.lexp_X1_meas hsv).pow 2).mono (𝓕.le _)).aestronglyMeasurable ?_
      refine Filter.Eventually.of_forall fun ω => ?_
      simp only [Pi.add_apply, Real.norm_eq_abs, lexpX1]
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (D.M (D.pr v) ω + D.M (D.pr s) ω)]
    exact hX1.sub (hAv.sub hAs)
  cont ω := by
    unfold lexpX2
    exact ((D.lexp_X1_cont s ω).pow 2).sub ((D.lexp_A_cont ω).sub continuous_const)
  mart u v hsu huv hvt W hW hWb := by
    obtain ⟨C, hC⟩ := hWb
    have hWm : StronglyMeasurable W := hW.mono (𝓕.le _)
    have hu := D.lexp_pr_val (hs0.trans hsu) ((huv.trans hvt).trans htT)
    have hv := D.lexp_pr_val ((hs0.trans hsu).trans huv) (hvt.trans htT)
    have hYm : Martingale (fun (w : Set.Icc (0:ℝ) T) ω => D.M w ω ^ 2 - D.A (w:ℝ) ω) 𝓕 Q :=
      D.mart2
    have hiY : ∀ w : Set.Icc (0:ℝ) T,
        Integrable (W * (fun ω => D.M w ω ^ 2 - D.A (w:ℝ) ω)) Q := fun w =>
      Integrable.bdd_mul (c := C) (hYm.integrable w) hWm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
    have hW2m : StronglyMeasurable[𝓕 (D.pr u)] (fun ω => 2 * W ω * D.M (D.pr s) ω) :=
      (stronglyMeasurable_const.mul hW).mul
        ((D.mart.1 (D.pr s)).mono (𝓕.mono (D.lexp_pr_mono hsu)))
    have hiW2 : ∀ w, Integrable ((fun ω => 2 * W ω * D.M (D.pr s) ω) * D.M w) Q := fun w => by
      have := (D.lexp_mul_int W hWm C hC (D.pr s) w).const_mul 2
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Pi.mul_apply]; ring
    have h1 := lexp_mart_weight hYm (D.lexp_pr_mono huv) hW (hiY _)
    have h2 := lexp_mart_weight D.mart (D.lexp_pr_mono huv) hW2m (hiW2 _)
    have e : (fun ω => W ω * (D.lexpX2 s v ω - D.lexpX2 s u ω)) = fun ω =>
        ((W * (fun ω => D.M (D.pr v) ω ^ 2 - D.A ((D.pr v : Set.Icc (0:ℝ) T):ℝ) ω)) ω -
          (W * (fun ω => D.M (D.pr u) ω ^ 2 - D.A ((D.pr u : Set.Icc (0:ℝ) T):ℝ) ω)) ω) -
        (((fun ω => 2 * W ω * D.M (D.pr s) ω) * D.M (D.pr v)) ω -
          ((fun ω => 2 * W ω * D.M (D.pr s) ω) * D.M (D.pr u)) ω) := by
      funext ω
      simp only [Pi.mul_apply, lexpX2, lexpX1, hu, hv]
      ring
    rw [e]
    have k1 := integral_sub ((hiY (D.pr v)).sub (hiY (D.pr u)))
      ((hiW2 (D.pr v)).sub (hiW2 (D.pr u)))
    have k2 := integral_sub (hiY (D.pr v)) (hiY (D.pr u))
    have k3 := integral_sub (hiW2 (D.pr v)) (hiW2 (D.pr u))
    simp only [Pi.sub_apply] at k1 k2 k3
    rw [k1, k2, k3, h1, h2]
    ring
structure lexpDS (Q : Measure Ω) (𝓖 : ℕ → MeasurableSpace Ω) (N B : ℕ → Ω → ℝ) (J : ℕ)
    (K h V : ℝ) : Prop where
  le : ∀ i, 𝓖 i ≤ mΩ
  mono : Monotone 𝓖
  Nm : ∀ i, StronglyMeasurable[𝓖 i] (N i)
  Bm : ∀ i, StronglyMeasurable[𝓖 i] (B i)
  N0 : ∀ ω, N 0 ω = 0
  B0 : ∀ ω, B 0 ω = 0
  NK : ∀ i ω, |N i ω| ≤ K
  Binc : ∀ i < J, ∀ ω, 0 ≤ B (i + 1) ω - B i ω
  Bh : ∀ i < J, ∀ ω, B (i + 1) ω - B i ω ≤ h
  BV : ∀ ω, B J ω ≤ V
  V0 : 0 ≤ V
  m1 : ∀ i < J, ∀ W : Ω → ℝ, StronglyMeasurable[𝓖 i] W → (∃ C, ∀ ω, |W ω| ≤ C) →
    ∫ ω, W ω * (N (i + 1) ω - N i ω) ∂Q = 0
  m2 : ∀ i < J, ∀ W : Ω → ℝ, StronglyMeasurable[𝓖 i] W → (∃ C, ∀ ω, |W ω| ≤ C) →
    ∫ ω, W ω * ((N (i + 1) ω - N i ω) ^ 2 - (B (i + 1) ω - B i ω)) ∂Q = 0
omit mΩ in
lemma lexp_ib {_ : MeasurableSpace Ω} {Q : Measure Ω} [IsFiniteMeasure Q] {f : Ω → ℝ}
    (hf : StronglyMeasurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f Q :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)
omit mΩ in
lemma lexp_abs_mul {f g : Ω → ℝ} {A B : ℝ} (hf : ∀ ω, |f ω| ≤ A) (hg : ∀ ω, |g ω| ≤ B) (ω : Ω) :
    |f ω * g ω| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul (hf ω) (hg ω) (abs_nonneg _) ((abs_nonneg _).trans (hf ω))
noncomputable def lexpSq (N : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range k, (N (i + 1) ω - N i ω) ^ 2
omit mΩ in
lemma lexpSq_nn (N : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : 0 ≤ lexpSq N k ω :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
omit mΩ in
lemma lexpSq_mono (N : ℕ → Ω → ℝ) (ω : Ω) {k l : ℕ} (hkl : k ≤ l) :
    lexpSq N k ω ≤ lexpSq N l ω :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkl) (fun _ _ _ => sq_nonneg _)
omit mΩ in
lemma lexpSq_sq (N : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    lexpSq N k ω ^ 2 = ∑ j ∈ Finset.range k,
      (2 * lexpSq N j ω * (N (j + 1) ω - N j ω) ^ 2 + ((N (j + 1) ω - N j ω) ^ 2) ^ 2) := by
  induction k with
  | zero => simp [lexpSq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp only [lexpSq, Finset.sum_range_succ]
    ring
section DS
variable {𝓖 : ℕ → MeasurableSpace Ω} {N B : ℕ → Ω → ℝ} {J : ℕ} {K h V : ℝ}
lemma lexpDS.Bmono (H : lexpDS Q 𝓖 N B J K h V) (ω : Ω) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ J) :
    B i ω ≤ B j ω := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := H.Binc j (by omega) ω
    have := ih (by omega)
    linarith
lemma lexpDS.Bnn (H : lexpDS Q 𝓖 N B J K h V) (ω : Ω) {i : ℕ} (hi : i ≤ J) : 0 ≤ B i ω := by
  have := H.Bmono ω (Nat.zero_le i) hi
  rwa [H.B0] at this
lemma lexpDS.BleV (H : lexpDS Q 𝓖 N B J K h V) (ω : Ω) {i : ℕ} (hi : i ≤ J) : B i ω ≤ V :=
  (H.Bmono ω hi le_rfl).trans (H.BV ω)
lemma lexpDS.Babs (H : lexpDS Q 𝓖 N B J K h V) (ω : Ω) {i : ℕ} (hi : i ≤ J) : |B i ω| ≤ V := by
  rw [abs_of_nonneg (H.Bnn ω hi)]; exact H.BleV ω hi
lemma lexpDS.dN (H : lexpDS Q 𝓖 N B J K h V) (i : ℕ) (ω : Ω) :
    |N (i + 1) ω - N i ω| ≤ 2 * K := by
  have := abs_sub (N (i + 1) ω) (N i ω)
  have := H.NK (i + 1) ω
  have := H.NK i ω
  linarith
lemma lexpDS.dB (H : lexpDS Q 𝓖 N B J K h V) {i : ℕ} (hi : i < J) (ω : Ω) :
    |B (i + 1) ω - B i ω| ≤ V := by
  rw [abs_of_nonneg (H.Binc i hi ω)]
  have := H.BleV ω (show i + 1 ≤ J by omega)
  have := H.Bnn ω hi.le
  linarith
lemma lexpDS.dN2 (H : lexpDS Q 𝓖 N B J K h V) (i : ℕ) (ω : Ω) :
    (N (i + 1) ω - N i ω) ^ 2 ≤ (2 * K) ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (H.dN i ω) 2
lemma lexpDS.Nm' (H : lexpDS Q 𝓖 N B J K h V) (i : ℕ) : StronglyMeasurable (N i) :=
  (H.Nm i).mono (H.le i)
lemma lexpDS.Bm' (H : lexpDS Q 𝓖 N B J K h V) (i : ℕ) : StronglyMeasurable (B i) :=
  (H.Bm i).mono (H.le i)
lemma lexpDS.dNm (H : lexpDS Q 𝓖 N B J K h V) {i j : ℕ} (hij : i < j) :
    StronglyMeasurable[𝓖 j] (fun ω => N (i + 1) ω - N i ω) :=
  ((H.Nm (i + 1)).mono (H.mono (by omega))).sub ((H.Nm i).mono (H.mono hij.le))
lemma lexpDS.dNm' (H : lexpDS Q 𝓖 N B J K h V) (i : ℕ) :
    StronglyMeasurable (fun ω => N (i + 1) ω - N i ω) :=
  (H.Nm' (i + 1)).sub (H.Nm' i)
lemma lexpDS.dBm' (H : lexpDS Q 𝓖 N B J K h V) (i : ℕ) :
    StronglyMeasurable (fun ω => B (i + 1) ω - B i ω) :=
  (H.Bm' (i + 1)).sub (H.Bm' i)
lemma lexpDS.sum_dB (H : lexpDS Q 𝓖 N B J K h V) (ω : Ω) :
    ∑ i ∈ Finset.range J, (B (i + 1) ω - B i ω) = B J ω := by
  rw [Finset.sum_range_sub (fun i => B i ω), H.B0, sub_zero]
lemma lexpDS.Sq_meas (H : lexpDS Q 𝓖 N B J K h V) {k j : ℕ} (hkj : k ≤ j) :
    StronglyMeasurable[𝓖 j] (lexpSq N k) := by
  have : lexpSq N k = fun ω => ∑ i ∈ Finset.range k, (N (i + 1) ω - N i ω) ^ 2 := rfl
  rw [this]
  exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
    (H.dNm (show i < j by have := Finset.mem_range.1 hi; omega)).pow 2
lemma lexpDS.Sq_bd (H : lexpDS Q 𝓖 N B J K h V) (k : ℕ) (ω : Ω) :
    |lexpSq N k ω| ≤ k * (2 * K) ^ 2 := by
  rw [abs_of_nonneg (lexpSq_nn N k ω)]
  unfold lexpSq
  calc _ ≤ ∑ i ∈ Finset.range k, (2 * K) ^ 2 := Finset.sum_le_sum fun i _ => H.dN2 i ω
    _ = _ := by simp
lemma lexpDS.ES [IsFiniteMeasure Q] (H : lexpDS Q 𝓖 N B J K h V) :
    ∫ ω, lexpSq N J ω ∂Q = ∫ ω, B J ω ∂Q := by
  have hx : ∀ i ∈ Finset.range J, Integrable (fun ω => (N (i + 1) ω - N i ω) ^ 2) Q :=
    fun i _ => lexp_ib ((H.dNm' i).pow 2) ((2 * K) ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact H.dN2 i ω
  have hy : ∀ i ∈ Finset.range J, Integrable (fun ω => B (i + 1) ω - B i ω) Q :=
    fun i hi => lexp_ib (H.dBm' i) V fun ω => H.dB (Finset.mem_range.1 hi) ω
  have e1 : (fun ω => lexpSq N J ω) =
      fun ω => ∑ i ∈ Finset.range J, (N (i + 1) ω - N i ω) ^ 2 := rfl
  rw [e1, integral_finsetSum _ hx]
  have : ∀ i ∈ Finset.range J, ∫ ω, (N (i + 1) ω - N i ω) ^ 2 ∂Q =
      ∫ ω, (B (i + 1) ω - B i ω) ∂Q := by
    intro i hi
    have := H.m2 i (Finset.mem_range.1 hi) (fun _ => 1) stronglyMeasurable_const
      ⟨1, fun _ => by simp⟩
    simp only [one_mul] at this
    rw [integral_sub (hx i hi) (hy i hi)] at this
    linarith
  rw [Finset.sum_congr rfl this, ← integral_finsetSum _ hy]
  congr 1
  funext ω
  exact H.sum_dB ω
lemma lexpDS.ES2 [IsProbabilityMeasure Q] (H : lexpDS Q 𝓖 N B J K h V) :
    ∫ ω, lexpSq N J ω ^ 2 ∂Q ≤ (2 * V + 4 * K ^ 2) * V := by
  have hx : ∀ i, Integrable (fun ω => (N (i + 1) ω - N i ω) ^ 2) Q :=
    fun i => lexp_ib ((H.dNm' i).pow 2) ((2 * K) ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact H.dN2 i ω
  have hSi : ∀ j, Integrable (lexpSq N j) Q := fun j =>
    lexp_ib ((H.Sq_meas le_rfl).mono (H.le j)) _ (H.Sq_bd j)
  have hterm : ∀ j ∈ Finset.range J, Integrable (fun ω =>
      2 * lexpSq N j ω * (N (j + 1) ω - N j ω) ^ 2 + ((N (j + 1) ω - N j ω) ^ 2) ^ 2) Q := by
    intro j _
    refine lexp_ib ((((stronglyMeasurable_const.mul ((H.Sq_meas le_rfl).mono (H.le j))).mul
      ((H.dNm' j).pow 2))).add (((H.dNm' j).pow 2).pow 2)) (2 * (j * (2 * K) ^ 2) * (2 * K) ^ 2
        + ((2 * K) ^ 2) ^ 2) fun ω => ?_
    have h1 := H.Sq_bd j ω
    have h2 := H.dN2 j ω
    have h3 := lexpSq_nn N j ω
    rw [abs_of_nonneg h3] at h1
    rw [abs_of_nonneg (by positivity)]
    have h4 : ((N (j + 1) ω - N j ω) ^ 2) ^ 2 ≤ ((2 * K) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) h2 2
    have h5 : lexpSq N j ω * (N (j + 1) ω - N j ω) ^ 2 ≤ (j * (2 * K) ^ 2) * (2 * K) ^ 2 :=
      mul_le_mul h1 h2 (sq_nonneg _) (h3.trans h1)
    nlinarith
  have hterm2 : ∀ j ∈ Finset.range J, Integrable (fun ω =>
      2 * lexpSq N j ω * (B (j + 1) ω - B j ω) + ((N (j + 1) ω - N j ω) ^ 2) ^ 2) Q := by
    intro j hj
    refine lexp_ib ((((stronglyMeasurable_const.mul ((H.Sq_meas le_rfl).mono (H.le j))).mul
      (H.dBm' j))).add (((H.dNm' j).pow 2).pow 2)) (2 * (j * (2 * K) ^ 2) * V
        + ((2 * K) ^ 2) ^ 2) fun ω => ?_
    have h1 := H.Sq_bd j ω
    have h2 := H.dB (Finset.mem_range.1 hj) ω
    have h3 := lexpSq_nn N j ω
    rw [abs_of_nonneg h3] at h1
    have h4 : ((N (j + 1) ω - N j ω) ^ 2) ^ 2 ≤ ((2 * K) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) (H.dN2 j ω) 2
    have h5 : |lexpSq N j ω * (B (j + 1) ω - B j ω)| ≤ (j * (2 * K) ^ 2) * V := by
      rw [abs_mul, abs_of_nonneg h3]
      exact mul_le_mul h1 h2 (abs_nonneg _) (h3.trans h1)
    calc _ ≤ |2 * lexpSq N j ω * (B (j + 1) ω - B j ω)| + |((N (j + 1) ω - N j ω) ^ 2) ^ 2| :=
          abs_add_le _ _
      _ ≤ _ := by
          have e : |2 * lexpSq N j ω * (B (j + 1) ω - B j ω)| =
              2 * |lexpSq N j ω * (B (j + 1) ω - B j ω)| := by rw [mul_assoc, abs_mul, abs_two]
          rw [e, abs_of_nonneg (show (0:ℝ) ≤ ((N (j + 1) ω - N j ω) ^ 2) ^ 2 from
            pow_nonneg (sq_nonneg _) 2)]
          linarith
  have e1 : (fun ω => lexpSq N J ω ^ 2) = fun ω => ∑ j ∈ Finset.range J,
      (2 * lexpSq N j ω * (N (j + 1) ω - N j ω) ^ 2 + ((N (j + 1) ω - N j ω) ^ 2) ^ 2) := by
    funext ω; exact lexpSq_sq N J ω
  rw [e1, integral_finsetSum _ hterm]
  have e2 : ∀ j ∈ Finset.range J, ∫ ω, (2 * lexpSq N j ω * (N (j + 1) ω - N j ω) ^ 2 +
      ((N (j + 1) ω - N j ω) ^ 2) ^ 2) ∂Q = ∫ ω, (2 * lexpSq N j ω * (B (j + 1) ω - B j ω) +
      ((N (j + 1) ω - N j ω) ^ 2) ^ 2) ∂Q := by
    intro j hj
    have hm := H.m2 j (Finset.mem_range.1 hj) (fun ω => 2 * lexpSq N j ω)
      (stronglyMeasurable_const.mul (H.Sq_meas le_rfl))
      ⟨2 * (j * (2 * K) ^ 2), fun ω => by
        rw [abs_mul, abs_two]; linarith [H.Sq_bd j ω]⟩
    have hA := hterm j hj
    have hB := hterm2 j hj
    have hd : ∫ ω, ((2 * lexpSq N j ω * (N (j + 1) ω - N j ω) ^ 2 +
        ((N (j + 1) ω - N j ω) ^ 2) ^ 2) - (2 * lexpSq N j ω * (B (j + 1) ω - B j ω) +
        ((N (j + 1) ω - N j ω) ^ 2) ^ 2)) ∂Q = 0 := by
      rw [← hm]; congr 1; funext ω; ring
    rw [integral_sub hA hB] at hd
    linarith
  rw [Finset.sum_congr rfl e2, ← integral_finsetSum _ hterm2]
  have hpt : ∀ ω, ∑ j ∈ Finset.range J, (2 * lexpSq N j ω * (B (j + 1) ω - B j ω) +
      ((N (j + 1) ω - N j ω) ^ 2) ^ 2) ≤ (2 * V + 4 * K ^ 2) * lexpSq N J ω := by
    intro ω
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.range J, 2 * lexpSq N j ω * (B (j + 1) ω - B j ω) ≤
        2 * lexpSq N J ω * V := by
      calc _ ≤ ∑ j ∈ Finset.range J, 2 * lexpSq N J ω * (B (j + 1) ω - B j ω) :=
            Finset.sum_le_sum fun j hj => by
              have := lexpSq_mono N ω (show j ≤ J by have := Finset.mem_range.1 hj; omega)
              have := H.Binc j (Finset.mem_range.1 hj) ω
              nlinarith
        _ = 2 * lexpSq N J ω * B J ω := by rw [← Finset.mul_sum, H.sum_dB]
        _ ≤ _ := by
            have := H.BV ω
            have := lexpSq_nn N J ω
            nlinarith
    have h2 : ∑ j ∈ Finset.range J, ((N (j + 1) ω - N j ω) ^ 2) ^ 2 ≤
        4 * K ^ 2 * lexpSq N J ω := by
      unfold lexpSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have := H.dN2 j ω
      have := sq_nonneg (N (j + 1) ω - N j ω)
      nlinarith
    linarith
  calc _ ≤ ∫ ω, (2 * V + 4 * K ^ 2) * lexpSq N J ω ∂Q :=
        integral_mono (integrable_finsetSum _ hterm2) ((hSi J).const_mul _) hpt
    _ = (2 * V + 4 * K ^ 2) * ∫ ω, B J ω ∂Q := by rw [integral_const_mul, H.ES]
    _ ≤ (2 * V + 4 * K ^ 2) * V := by
        have hK := sq_nonneg K
        refine mul_le_mul_of_nonneg_left ?_ (by linarith [H.V0])
        calc ∫ ω, B J ω ∂Q ≤ ∫ _, V ∂Q :=
              integral_mono (lexp_ib (H.Bm' J) V fun ω => H.Babs ω le_rfl)
                (integrable_const V) fun ω => H.BV ω
          _ = V := by simp
end DS
omit mΩ in
lemma lexp_exp3 (r : ℝ) : |Real.exp r - 1 - r - r ^ 2 / 2| ≤ |r| ^ 3 * Real.exp |r| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (r : ℂ) 3
  have e : Complex.exp r - ∑ m ∈ Finset.range 3, (r : ℂ) ^ m / (m.factorial : ℂ) =
      ((Real.exp r - 1 - r - r ^ 2 / 2 : ℝ) : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial, Complex.ofReal_exp]
    ring
  rw [e] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h
omit mΩ in
lemma lexp_taylor (p q R0 : ℝ) (hq : 0 ≤ q) (hR : |p| + q ≤ R0) :
    |Real.exp (p - q) - 1 - (p + (p ^ 2 - 2 * q) / 2)| ≤
      Real.exp R0 * (4 * (|p| ^ 3 + q ^ 3)) + q ^ 2 / 2 + |p| * q := by
  have h3 := lexp_exp3 (p - q)
  have hr : |p - q| ≤ |p| + q := by
    calc |p - q| ≤ |p| + |q| := abs_sub _ _
      _ = |p| + q := by rw [abs_of_nonneg hq]
  have hexp : Real.exp |p - q| ≤ Real.exp R0 := Real.exp_le_exp.2 (hr.trans hR)
  have hcube : |p - q| ^ 3 ≤ 4 * (|p| ^ 3 + q ^ 3) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hr 3
    have ha := abs_nonneg p
    nlinarith [mul_nonneg (add_nonneg ha hq) (sq_nonneg (|p| - q))]
  have e : Real.exp (p - q) - 1 - (p + (p ^ 2 - 2 * q) / 2) =
      (Real.exp (p - q) - 1 - (p - q) - (p - q) ^ 2 / 2) + (q ^ 2 - 2 * p * q) / 2 := by ring
  rw [e]
  have h4 : |(q ^ 2 - 2 * p * q) / 2| ≤ q ^ 2 / 2 + |p| * q := by
    have : |q ^ 2 - 2 * p * q| ≤ q ^ 2 + 2 * |p| * q := by
      calc _ ≤ |q ^ 2| + |2 * p * q| := abs_sub _ _
        _ = q ^ 2 + 2 * |p| * q := by
          rw [abs_of_nonneg (sq_nonneg q), abs_mul, abs_mul, abs_two, abs_of_nonneg hq]
    rw [abs_div, abs_two]
    linarith
  have h5 : |p - q| ^ 3 * Real.exp |p - q| ≤ 4 * (|p| ^ 3 + q ^ 3) * Real.exp R0 :=
    mul_le_mul hcube hexp (Real.exp_pos _).le (by positivity)
  calc _ ≤ |Real.exp (p - q) - 1 - (p - q) - (p - q) ^ 2 / 2| + |(q ^ 2 - 2 * p * q) / 2| :=
        abs_add_le _ _
    _ ≤ 4 * (|p| ^ 3 + q ^ 3) * Real.exp R0 + (q ^ 2 / 2 + |p| * q) := add_le_add (h3.trans h5) h4
    _ = _ := by ring
noncomputable def lexpF (c : Ω → ℝ) (N B : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  Real.exp (c ω * N i ω - c ω ^ 2 / 2 * B i ω)
omit mΩ in
lemma lexp_term {g F E0 E1 c x y L K δ h V : ℝ} (hg : |g| ≤ 1) (hF0 : 0 ≤ F) (hF : F ≤ E0)
    (hL0 : 0 ≤ L) (hc : |c| ≤ L) (hx : |x| ≤ δ) (hxK : |x| ≤ 2 * K) (hy0 : 0 ≤ y) (hyh : y ≤ h)
    (hyV : y ≤ V) (hE1 : E1 = Real.exp (2 * L * K + L ^ 2 / 2 * V)) :
    |g * F * (Real.exp (c * x - c ^ 2 / 2 * y) - 1 -
        (c * x + ((c * x) ^ 2 - 2 * (c ^ 2 / 2 * y)) / 2))| ≤
      E0 * (4 * E1 * L ^ 3 * δ) * x ^ 2 +
        E0 * (4 * E1 * (L ^ 2 / 2) ^ 3 * h * V + (L ^ 2 / 2) ^ 2 * h / 2 +
          L * (L ^ 2 / 2) * δ) * y := by
  have hc2 : c ^ 2 ≤ L ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have ha0 : 0 ≤ L ^ 2 / 2 := by positivity
  have hh0 : 0 ≤ h := hy0.trans hyh
  have hV0 : 0 ≤ V := hy0.trans hyV
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hx
  have hq0 : 0 ≤ c ^ 2 / 2 * y := by positivity
  have hqa : c ^ 2 / 2 * y ≤ L ^ 2 / 2 * y := by nlinarith
  have hp : |c * x| ≤ L * |x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have hR : |c * x| + c ^ 2 / 2 * y ≤ 2 * L * K + L ^ 2 / 2 * V := by
    have := mul_le_mul_of_nonneg_left hxK hL0
    have := mul_le_mul_of_nonneg_left hyV ha0
    nlinarith
  have hT := lexp_taylor (c * x) (c ^ 2 / 2 * y) _ hq0 hR
  rw [← hE1] at hT
  have hE1pos : 0 ≤ E1 := hE1 ▸ (Real.exp_pos _).le
  set p := c * x with hpdef
  set q := c ^ 2 / 2 * y with hqdef
  set a := L ^ 2 / 2 with hadef
  have h1 : |p| ^ 3 ≤ L ^ 3 * δ * x ^ 2 := by
    calc |p| ^ 3 ≤ (L * |x|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hp 3
      _ = L ^ 3 * |x| * x ^ 2 := by rw [mul_pow, ← sq_abs x]; ring
      _ ≤ L ^ 3 * δ * x ^ 2 := by gcongr
  have hah : a * y ≤ a * h := mul_le_mul_of_nonneg_left hyh ha0
  have haV : a * y ≤ a * V := mul_le_mul_of_nonneg_left hyV ha0
  have hay0 : 0 ≤ a * y := by positivity
  have h2 : q ^ 3 ≤ a ^ 3 * h * V * y := by
    have hqh : q ≤ a * h := hqa.trans hah
    have hqV : q ≤ a * V := hqa.trans haV
    calc q ^ 3 = q * q * q := by ring
      _ ≤ (a * h) * (a * V) * (a * y) :=
          mul_le_mul (mul_le_mul hqh hqV hq0 (by positivity)) hqa hq0 (by positivity)
      _ = _ := by ring
  have h3 : q ^ 2 ≤ a ^ 2 * h * y := by
    calc q ^ 2 = q * q := by ring
      _ ≤ (a * h) * (a * y) := mul_le_mul (hqa.trans hah) hqa hq0 (by positivity)
      _ = _ := by ring
  have h4 : |p| * q ≤ L * a * δ * y := by
    have hpδ : |p| ≤ L * δ := hp.trans (mul_le_mul_of_nonneg_left hx hL0)
    calc |p| * q ≤ (L * δ) * (a * y) := mul_le_mul hpδ hqa hq0 (by positivity)
      _ = _ := by ring
  have hE0 : 0 ≤ E0 := hF0.trans hF
  have hErr : |Real.exp (p - q) - 1 - (p + (p ^ 2 - 2 * q) / 2)| ≤
      4 * E1 * L ^ 3 * δ * x ^ 2 + (4 * E1 * a ^ 3 * h * V + a ^ 2 * h / 2 + L * a * δ) * y := by
    have k1 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4 * E1)
    have k2 := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4 * E1)
    nlinarith
  rw [abs_mul, abs_mul, abs_of_nonneg hF0]
  calc |g| * F * |Real.exp (p - q) - 1 - (p + (p ^ 2 - 2 * q) / 2)| ≤
      1 * E0 * (4 * E1 * L ^ 3 * δ * x ^ 2 +
        (4 * E1 * a ^ 3 * h * V + a ^ 2 * h / 2 + L * a * δ) * y) := by
        gcongr
    _ = _ := by ring
section DS2
variable {𝓖 : ℕ → MeasurableSpace Ω} {N B : ℕ → Ω → ℝ} {J : ℕ} {K h V : ℝ}
lemma lexpDS.main [IsProbabilityMeasure Q] (H : lexpDS Q 𝓖 N B J K h V) {c : Ω → ℝ}
    (hc : StronglyMeasurable[𝓖 0] c) {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ ω, |c ω| ≤ L)
    {G : Set Ω} (hG : MeasurableSet[𝓖 0] G) {δ : Ω → ℝ} (hδm : StronglyMeasurable δ)
    (hδ : ∀ i < J, ∀ ω, |N (i + 1) ω - N i ω| ≤ δ ω) (hδ0 : ∀ ω, 0 ≤ δ ω)
    (hδK : ∀ ω, δ ω ≤ 2 * K) (hh0 : 0 ≤ h) {η : ℝ} (hη : 0 < η) :
    |∫ ω, G.indicator (fun _ => (1:ℝ)) ω * (lexpF c N B J ω - 1) ∂Q| ≤
      Real.exp (L * K) * (4 * Real.exp (2 * L * K + L ^ 2 / 2 * V) * L ^ 3 / (2 * η)
        + L * (L ^ 2 / 2) * V / (4 * η)) * ∫ ω, δ ω ^ 2 ∂Q
      + Real.exp (L * K) * (4 * Real.exp (2 * L * K + L ^ 2 / 2 * V) * L ^ 3 * η / 2)
        * ((2 * V + 4 * K ^ 2) * V)
      + Real.exp (L * K) * ((4 * Real.exp (2 * L * K + L ^ 2 / 2 * V) * (L ^ 2 / 2) ^ 3 * h * V
        + (L ^ 2 / 2) ^ 2 * h / 2 + L * (L ^ 2 / 2) * η) * V) := by
  set E0 := Real.exp (L * K) with hE0
  set E1 := Real.exp (2 * L * K + L ^ 2 / 2 * V) with hE1
  set g : Ω → ℝ := G.indicator (fun _ => (1:ℝ)) with hgdef
  set F := lexpF c N B with hFdef
  have hgm : StronglyMeasurable[𝓖 0] g := stronglyMeasurable_const.indicator hG
  have hg1 : ∀ ω, |g ω| ≤ 1 := fun ω => by
    by_cases hω : ω ∈ G <;> simp [hgdef, Set.indicator_of_mem, Set.indicator_of_notMem, hω]
  have hgi : ∀ i, StronglyMeasurable[𝓖 i] g := fun i => hgm.mono (H.mono (Nat.zero_le i))
  have hci : ∀ i, StronglyMeasurable[𝓖 i] c := fun i => hc.mono (H.mono (Nat.zero_le i))
  have hFm : ∀ i, StronglyMeasurable[𝓖 i] (F i) := fun i => by
    show StronglyMeasurable[𝓖 i] (fun ω => Real.exp (c ω * N i ω - c ω ^ 2 / 2 * B i ω))
    exact Real.continuous_exp.comp_stronglyMeasurable
      (((hci i).mul (H.Nm i)).sub ((((hci i).pow 2).measurable.div_const 2).stronglyMeasurable.mul (H.Bm i)))
  have hF0 : ∀ i ω, 0 ≤ F i ω := fun i ω => (Real.exp_pos _).le
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (H.NK 0 (nonempty_of_isProbabilityMeasure Q).some)
  have hFb : ∀ i ≤ J, ∀ ω, F i ω ≤ E0 := by
    intro i hi ω
    refine Real.exp_le_exp.2 ?_
    have h1 : c ω * N i ω ≤ L * K := by
      calc c ω * N i ω ≤ |c ω * N i ω| := le_abs_self _
        _ = |c ω| * |N i ω| := abs_mul _ _
        _ ≤ L * K := mul_le_mul (hL ω) (H.NK i ω) (abs_nonneg _) hL0
    have h2 : 0 ≤ c ω ^ 2 / 2 * B i ω := mul_nonneg (by positivity) (H.Bnn ω hi)
    linarith
  have hFabs : ∀ i ≤ J, ∀ ω, |F i ω| ≤ E0 := fun i hi ω => by
    rw [abs_of_nonneg (hF0 i ω)]; exact hFb i hi ω
  have hF00 : ∀ ω, F 0 ω = 1 := fun ω => by simp [hFdef, lexpF, H.N0, H.B0]
  have hc2 : ∀ ω, |c ω ^ 2 / 2| ≤ L ^ 2 / 2 := fun ω => by
    rw [abs_of_nonneg (by positivity)]
    have : c ω ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL ω) 2
    linarith
  let Err : ℕ → Ω → ℝ := fun i ω =>
    Real.exp (c ω * (N (i + 1) ω - N i ω) - c ω ^ 2 / 2 * (B (i + 1) ω - B i ω)) - 1 -
      (c ω * (N (i + 1) ω - N i ω) + ((c ω * (N (i + 1) ω - N i ω)) ^ 2 -
        2 * (c ω ^ 2 / 2 * (B (i + 1) ω - B i ω))) / 2)
  have hstep : ∀ i ω, F (i + 1) ω = F i ω * Real.exp (c ω * (N (i + 1) ω - N i ω) -
      c ω ^ 2 / 2 * (B (i + 1) ω - B i ω)) := fun i ω => by
    simp only [hFdef, lexpF]
    rw [← Real.exp_add]; congr 1; ring
  have key : ∀ i < J, ∫ ω, g ω * (F (i + 1) ω - F i ω) ∂Q = ∫ ω, g ω * F i ω * Err i ω ∂Q := by
    intro i hi
    have hA : Integrable (fun ω => g ω * (F (i + 1) ω - F i ω)) Q := by
      refine lexp_ib (((hgi 0).mono (H.le 0)).mul
        (((hFm (i + 1)).mono (H.le _)).sub ((hFm i).mono (H.le _)))) (1 * E0)
        (lexp_abs_mul hg1 fun ω => ?_)
      have := hFb (i + 1) hi ω
      have := hFb i hi.le ω
      have := hF0 (i + 1) ω
      have := hF0 i ω
      rw [abs_le]; constructor <;> linarith
    have hW1 : StronglyMeasurable[𝓖 i] (fun ω => g ω * F i ω * c ω) :=
      ((hgi i).mul (hFm i)).mul (hci i)
    have hW1b : ∀ ω, |g ω * F i ω * c ω| ≤ 1 * E0 * L :=
      lexp_abs_mul (lexp_abs_mul hg1 (hFabs i hi.le)) hL
    have hW2 : StronglyMeasurable[𝓖 i] (fun ω => g ω * F i ω * (c ω ^ 2 / 2)) :=
      ((hgi i).mul (hFm i)).mul (((hci i).pow 2).measurable.div_const 2).stronglyMeasurable
    have hW2b : ∀ ω, |g ω * F i ω * (c ω ^ 2 / 2)| ≤ 1 * E0 * (L ^ 2 / 2) :=
      lexp_abs_mul (lexp_abs_mul hg1 (hFabs i hi.le)) hc2
    have hxb : ∀ ω, |N (i + 1) ω - N i ω| ≤ 2 * K := H.dN i
    have hzb : ∀ ω, |(N (i + 1) ω - N i ω) ^ 2 - (B (i + 1) ω - B i ω)| ≤ (2 * K) ^ 2 + V :=
      fun ω => by
        have := H.dN2 i ω
        have := H.dB hi ω
        have := sq_nonneg (N (i + 1) ω - N i ω)
        calc _ ≤ |(N (i + 1) ω - N i ω) ^ 2| + |B (i + 1) ω - B i ω| := abs_sub _ _
          _ ≤ _ := by rw [abs_of_nonneg (sq_nonneg _)]; linarith
    have hB1 : Integrable (fun ω => g ω * F i ω * c ω * (N (i + 1) ω - N i ω)) Q :=
      lexp_ib ((hW1.mono (H.le i)).mul (H.dNm' i)) _ (lexp_abs_mul hW1b hxb)
    have hB2 : Integrable (fun ω => g ω * F i ω * (c ω ^ 2 / 2) *
        ((N (i + 1) ω - N i ω) ^ 2 - (B (i + 1) ω - B i ω))) Q :=
      lexp_ib ((hW2.mono (H.le i)).mul (((H.dNm' i).pow 2).sub (H.dBm' i))) _
        (lexp_abs_mul hW2b hzb)
    have m1 := H.m1 i hi _ hW1 ⟨_, hW1b⟩
    have m2 := H.m2 i hi _ hW2 ⟨_, hW2b⟩
    have e : (fun ω => g ω * F i ω * Err i ω) = fun ω => g ω * (F (i + 1) ω - F i ω) -
        g ω * F i ω * c ω * (N (i + 1) ω - N i ω) -
        g ω * F i ω * (c ω ^ 2 / 2) * ((N (i + 1) ω - N i ω) ^ 2 - (B (i + 1) ω - B i ω)) := by
      funext ω
      rw [hstep i ω]
      simp only [Err]
      ring
    rw [e]
    have k1 := integral_sub (hA.sub hB1) hB2
    have k2 := integral_sub hA hB1
    simp only [Pi.sub_apply] at k1 k2
    rw [k1, k2, m1, m2]
    ring
  have hAi : ∀ i ∈ Finset.range J, Integrable (fun ω => g ω * (F (i + 1) ω - F i ω)) Q := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    refine lexp_ib (((hgi 0).mono (H.le 0)).mul
      (((hFm (i + 1)).mono (H.le _)).sub ((hFm i).mono (H.le _)))) (1 * E0)
      (lexp_abs_mul hg1 fun ω => ?_)
    have := hFb (i + 1) hi ω
    have := hFb i hi.le ω
    have := hF0 (i + 1) ω
    have := hF0 i ω
    rw [abs_le]; constructor <;> linarith
  have htel : ∫ ω, g ω * (lexpF c N B J ω - 1) ∂Q =
      ∑ i ∈ Finset.range J, ∫ ω, g ω * F i ω * Err i ω ∂Q := by
    rw [← Finset.sum_congr rfl fun i hi => key i (Finset.mem_range.1 hi),
      ← integral_finsetSum _ hAi]
    congr 1; funext ω
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => F i ω), hF00]
  set C0 := 4 * E1 * (L ^ 2 / 2) ^ 3 * h * V + (L ^ 2 / 2) ^ 2 * h / 2 with hC0
  have hbd_i : ∀ i ∈ Finset.range J, |∫ ω, g ω * F i ω * Err i ω ∂Q| ≤
      ∫ ω, (E0 * (4 * E1 * L ^ 3 * δ ω) * (N (i + 1) ω - N i ω) ^ 2 +
        E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * (B (i + 1) ω - B i ω)) ∂Q := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have hint : Integrable (fun ω => E0 * (4 * E1 * L ^ 3 * δ ω) * (N (i + 1) ω - N i ω) ^ 2 +
        E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * (B (i + 1) ω - B i ω)) Q := by
      refine Integrable.add ?_ ?_
      · refine lexp_ib ((stronglyMeasurable_const.mul (stronglyMeasurable_const.mul hδm)).mul
          ((H.dNm' i).pow 2)) _ (lexp_abs_mul (A := |E0| * (|4 * E1 * L ^ 3| * (2 * K))) (B := (2 * K) ^ 2)
          (fun ω => ?_) (fun ω => ?_))
        · rw [abs_mul, abs_mul]
          gcongr
          rw [abs_of_nonneg (hδ0 ω)]; exact hδK ω
        · rw [abs_of_nonneg (sq_nonneg _)]; exact H.dN2 i ω
      · refine lexp_ib ((stronglyMeasurable_const.mul (stronglyMeasurable_const.add
          (stronglyMeasurable_const.mul hδm))).mul (H.dBm' i)) _
          (lexp_abs_mul (A := |E0| * (|C0| + |L * (L ^ 2 / 2)| * (2 * K)))
          (fun ω => ?_) (H.dB hi))
        rw [abs_mul]
        gcongr
        calc _ ≤ |C0| + |L * (L ^ 2 / 2) * δ ω| := abs_add_le _ _
          _ ≤ _ := by
            rw [abs_mul (L * (L ^ 2 / 2))]
            gcongr
            rw [abs_of_nonneg (hδ0 ω)]; exact hδK ω
    have hyV : ∀ ω, B (i + 1) ω - B i ω ≤ V := fun ω => by
      have := H.Binc i hi ω
      have := H.BleV ω (show i + 1 ≤ J by omega)
      have := H.Bnn ω hi.le
      linarith
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact lexp_term (hg1 ω) (hF0 i ω) (hFb i hi.le ω) hL0 (hL ω) (hδ i hi ω) (H.dN i ω)
      (H.Binc i hi ω) (H.Bh i hi ω) (hyV ω) hE1
  have hbi : ∀ i ∈ Finset.range J, Integrable (fun ω => E0 * (4 * E1 * L ^ 3 * δ ω) *
      (N (i + 1) ω - N i ω) ^ 2 + E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * (B (i + 1) ω - B i ω)) Q := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    refine Integrable.add ?_ ?_
    · refine lexp_ib ((stronglyMeasurable_const.mul (stronglyMeasurable_const.mul hδm)).mul
        ((H.dNm' i).pow 2)) _ (lexp_abs_mul (A := |E0| * (|4 * E1 * L ^ 3| * (2 * K))) (B := (2 * K) ^ 2)
        (fun ω => ?_) (fun ω => ?_))
      · rw [abs_mul, abs_mul]
        gcongr
        rw [abs_of_nonneg (hδ0 ω)]; exact hδK ω
      · rw [abs_of_nonneg (sq_nonneg _)]; exact H.dN2 i ω
    · refine lexp_ib ((stronglyMeasurable_const.mul (stronglyMeasurable_const.add
        (stronglyMeasurable_const.mul hδm))).mul (H.dBm' i)) _
        (lexp_abs_mul (A := |E0| * (|C0| + |L * (L ^ 2 / 2)| * (2 * K)))
        (fun ω => ?_) (H.dB hi))
      rw [abs_mul]
      gcongr
      calc _ ≤ |C0| + |L * (L ^ 2 / 2) * δ ω| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul (L * (L ^ 2 / 2))]
          gcongr
          rw [abs_of_nonneg (hδ0 ω)]; exact hδK ω
  have hh0' : 0 ≤ h := hh0
  have hE0p : 0 ≤ E0 := (Real.exp_pos _).le
  have hE1p : 0 ≤ E1 := (Real.exp_pos _).le
  have hC00 : 0 ≤ C0 := by
    rw [hC0]
    exact add_nonneg (mul_nonneg (mul_nonneg (by positivity) hh0) H.V0)
      (div_nonneg (mul_nonneg (by positivity) hh0) two_pos.le)
  have hpt : ∀ ω, ∑ i ∈ Finset.range J, (E0 * (4 * E1 * L ^ 3 * δ ω) * (N (i + 1) ω - N i ω) ^ 2 +
        E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * (B (i + 1) ω - B i ω)) ≤
      E0 * (4 * E1 * L ^ 3 / (2 * η) + L * (L ^ 2 / 2) * V / (4 * η)) * δ ω ^ 2 +
      E0 * (4 * E1 * L ^ 3 * η / 2) * lexpSq N J ω ^ 2 +
      E0 * ((C0 + L * (L ^ 2 / 2) * η) * V) := by
    intro ω
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, H.sum_dB]
    have eS : ∑ i ∈ Finset.range J, (N (i + 1) ω - N i ω) ^ 2 = lexpSq N J ω := rfl
    rw [eS]
    have hδω := hδ0 ω
    have hS0 := lexpSq_nn N J ω
    have hBJ0 := H.Bnn ω le_rfl
    have hBJV := H.BV ω
    have am1 : δ ω * lexpSq N J ω ≤ δ ω ^ 2 / (2 * η) + η * lexpSq N J ω ^ 2 / 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (δ ω - η * lexpSq N J ω)]
    have am2 : δ ω ≤ δ ω ^ 2 / (4 * η) + η := by
      rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (δ ω - 2 * η)]
    have k1 : E0 * (4 * E1 * L ^ 3 * δ ω) * lexpSq N J ω ≤
        E0 * (4 * E1 * L ^ 3) * (δ ω ^ 2 / (2 * η) + η * lexpSq N J ω ^ 2 / 2) := by
      rw [show E0 * (4 * E1 * L ^ 3 * δ ω) * lexpSq N J ω =
        E0 * (4 * E1 * L ^ 3) * (δ ω * lexpSq N J ω) by ring]
      exact mul_le_mul_of_nonneg_left am1 (by positivity)
    have k2a : δ ω * B J ω ≤ (δ ω ^ 2 / (4 * η) + η) * V :=
      mul_le_mul am2 hBJV hBJ0 (hδω.trans am2)
    have k2 : E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * B J ω ≤
        E0 * C0 * V + E0 * (L * (L ^ 2 / 2)) * ((δ ω ^ 2 / (4 * η) + η) * V) := by
      calc E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * B J ω =
          E0 * C0 * B J ω + E0 * (L * (L ^ 2 / 2)) * (δ ω * B J ω) := by ring
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hBJV (by positivity))
            (mul_le_mul_of_nonneg_left k2a (by positivity))
    calc _ ≤ E0 * (4 * E1 * L ^ 3) * (δ ω ^ 2 / (2 * η) + η * lexpSq N J ω ^ 2 / 2) +
        (E0 * C0 * V + E0 * (L * (L ^ 2 / 2)) * ((δ ω ^ 2 / (4 * η) + η) * V)) := add_le_add k1 k2
      _ = _ := by ring
  have hSm : StronglyMeasurable (lexpSq N J) := (H.Sq_meas le_rfl).mono (H.le J)
  have hδ2 : Integrable (fun ω => δ ω ^ 2) Q := lexp_ib (hδm.pow 2) ((2 * K) ^ 2) fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hδ0 ω) (hδK ω) 2
  have hS2i : Integrable (fun ω => lexpSq N J ω ^ 2) Q :=
    lexp_ib (hSm.pow 2) ((J * (2 * K) ^ 2) ^ 2) fun ω => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (H.Sq_bd J ω) 2
  set α := E0 * (4 * E1 * L ^ 3 / (2 * η) + L * (L ^ 2 / 2) * V / (4 * η)) with hα
  set β := E0 * (4 * E1 * L ^ 3 * η / 2) with hβ
  set γ := E0 * ((C0 + L * (L ^ 2 / 2) * η) * V) with hγ
  have hA1 : Integrable (fun ω => α * δ ω ^ 2) Q := hδ2.const_mul α
  have hA2 : Integrable (fun ω => β * lexpSq N J ω ^ 2) Q := hS2i.const_mul β
  have hA12 : Integrable (fun ω => α * δ ω ^ 2 + β * lexpSq N J ω ^ 2) Q := hA1.add hA2
  have hA : Integrable (fun ω => α * δ ω ^ 2 + β * lexpSq N J ω ^ 2 + γ) Q :=
    hA12.add (integrable_const γ)
  have I1 : ∫ ω, (α * δ ω ^ 2 + β * lexpSq N J ω ^ 2 + γ) ∂Q =
      α * ∫ ω, δ ω ^ 2 ∂Q + β * ∫ ω, lexpSq N J ω ^ 2 ∂Q + γ := by
    rw [integral_add hA12 (integrable_const γ), integral_add hA1 hA2, integral_const_mul,
      integral_const_mul]
    simp
  have hβ0 : 0 ≤ β := by positivity
  have hS2 := H.ES2
  have htel' : ∫ ω, g ω * (F J ω - 1) ∂Q =
      ∑ i ∈ Finset.range J, ∫ ω, g ω * F i ω * Err i ω ∂Q := htel
  rw [htel']
  calc |∑ i ∈ Finset.range J, ∫ ω, g ω * F i ω * Err i ω ∂Q|
      ≤ ∑ i ∈ Finset.range J, |∫ ω, g ω * F i ω * Err i ω ∂Q| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range J, ∫ ω, (E0 * (4 * E1 * L ^ 3 * δ ω) * (N (i + 1) ω - N i ω) ^ 2 +
        E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * (B (i + 1) ω - B i ω)) ∂Q := Finset.sum_le_sum hbd_i
    _ = ∫ ω, ∑ i ∈ Finset.range J, (E0 * (4 * E1 * L ^ 3 * δ ω) * (N (i + 1) ω - N i ω) ^ 2 +
        E0 * (C0 + L * (L ^ 2 / 2) * δ ω) * (B (i + 1) ω - B i ω)) ∂Q :=
        (integral_finsetSum _ hbi).symm
    _ ≤ ∫ ω, (α * δ ω ^ 2 + β * lexpSq N J ω ^ 2 + γ) ∂Q :=
        integral_mono (integrable_finsetSum _ hbi) hA hpt
    _ = α * ∫ ω, δ ω ^ 2 ∂Q + β * ∫ ω, lexpSq N J ω ^ 2 ∂Q + γ := I1
    _ ≤ α * ∫ ω, δ ω ^ 2 ∂Q + β * ((2 * V + 4 * K ^ 2) * V) + γ := by
        have := mul_le_mul_of_nonneg_left hS2 hβ0
        linarith
end DS2
noncomputable def lexpN (D : MD T 𝓕 Q) (s t K : ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  D.lexpX1 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω
noncomputable def lexpB (D : MD T 𝓕 Q) (s t K : ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  D.A (min (lexpG s t n i) (D.lexpSig s t K ω)) ω - D.A s ω
omit mΩ in
lemma lexp_min_sub {a b σ : ℝ} (hab : a ≤ b) : min b σ - min a σ ≤ b - a := by
  rcases le_total b σ with h1 | h1 <;> rcases le_total a σ with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;> linarith
section Loc
variable (D : MD T 𝓕 Q) {s t : ℝ} (K : ℝ)
lemma lexp_S_nn [IsProbabilityMeasure Q] : 0 ≤ D.S :=
  (D.a_nonneg D.t0 (nonempty_of_isProbabilityMeasure Q).some).trans (D.a_le _ _)
lemma lexp_DS [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hK : 0 ≤ K)
    (n : ℕ) :
    lexpDS Q (fun i => 𝓕 (D.pr (lexpG s t n i))) (D.lexpN s t K n) (D.lexpB s t K n) (2 ^ n) K
      (D.S * ((t - s) / 2 ^ n)) (D.S * (t - s)) where
  le i := 𝓕.le _
  mono i j hij := 𝓕.mono (D.lexp_pr_mono (lexpG_mono hst n hij))
  Nm i := D.lexpStopSig_meas K D.lexp_X1_PM hst n i
  Bm i := by
    have h := D.lexpStopSig_meas K (D.lexp_X2_PM hs0 htT) hst n i
    have h1 := D.lexpStopSig_meas K (D.lexp_X1_PM (s := s) (t := t)) hst n i
    have e : D.lexpB s t K n i = fun ω =>
        (D.lexpX1 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω) ^ 2 -
          D.lexpX2 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω := by
      funext ω; simp only [lexpB, lexpX2]; ring
    rw [e]; exact (h1.pow 2).sub h
  N0 ω := by
    simp [lexpN, lexpG_zero, min_eq_left (D.lexpSig_mem K hst ω).1, lexp_X1_self]
  B0 ω := by simp [lexpB, lexpG_zero, min_eq_left (D.lexpSig_mem K hst ω).1]
  NK i ω := D.lexp_bound K hst hK ω _ (lexpG_mem hst n i).1
  Binc i _ ω := by
    have := D.lexp_A_mono ω
      (min_le_min_right (D.lexpSig s t K ω) (lexpG_mono hst n (Nat.le_succ i)))
    simp only [lexpB]; linarith
  Bh i _ ω := by
    have hm := lexp_min_sub (σ := D.lexpSig s t K ω) (lexpG_mono hst n (Nat.le_succ i))
    have h1 := D.lexp_A_lip ω
      (min_le_min_right (D.lexpSig s t K ω) (lexpG_mono hst n (Nat.le_succ i)))
    have hstep := lexpG_step hst n i
    have hS := D.lexp_S_nn
    have h2 := mul_le_mul_of_nonneg_left (hm.trans hstep) hS
    simp only [lexpB]; linarith
  BV ω := by
    have hσ := D.lexpSig_mem K hst ω
    have hg := lexpG_mem hst n (2 ^ n)
    have h1 : s ≤ min (lexpG s t n (2 ^ n)) (D.lexpSig s t K ω) := le_min hg.1 hσ.1
    have h2 : min (lexpG s t n (2 ^ n)) (D.lexpSig s t K ω) ≤ t := (min_le_left _ _).trans hg.2
    have h3 := D.lexp_A_lip ω h1
    have h4 := mul_le_mul_of_nonneg_left (sub_le_sub_right h2 s) D.lexp_S_nn
    simp only [lexpB]; linarith
  V0 := mul_nonneg D.lexp_S_nn (sub_nonneg.2 hst)
  m1 i _ W hW hWb := D.lexp_stop_sig K D.lexp_X1_PM hst n i (i + 1) (Nat.le_succ i) W hW hWb
  m2 i _ W hW hWb := by
    obtain ⟨C, hC⟩ := hWb
    have hWm : StronglyMeasurable W := hW.mono (𝓕.le _)
    have hX2 := D.lexp_stop_sig K (D.lexp_X2_PM hs0 htT) hst n i (i + 1) (Nat.le_succ i) W hW
      ⟨C, hC⟩
    have hNi := D.lexpStopSig_meas K (D.lexp_X1_PM (s := s) (t := t)) hst n i
    have hX1 := D.lexp_stop_sig K (D.lexp_X1_PM (s := s) (t := t)) hst n i (i + 1)
      (Nat.le_succ i) (fun ω => 2 * W ω * D.lexpN s t K n i ω)
      ((stronglyMeasurable_const.mul hW).mul hNi)
      ⟨2 * C * K, fun ω => by
        rw [abs_mul, abs_mul, abs_two]
        have := D.lexp_bound K hst hK ω (lexpG s t n i) (lexpG_mem hst n i).1
        have h0 : 0 ≤ C := (abs_nonneg _).trans (hC ω)
        calc 2 * |W ω| * |D.lexpN s t K n i ω| ≤ 2 * C * K := by
              have := mul_le_mul (hC ω) this (abs_nonneg _) h0
              unfold lexpN; linarith⟩
    have hb : ∀ ω, ‖W ω‖ ≤ C := fun ω => by rw [Real.norm_eq_abs]; exact hC ω
    have hI2 : ∀ j, Integrable (fun ω => W ω *
        D.lexpX2 s (min (lexpG s t n j) (D.lexpSig s t K ω)) ω) Q := fun j =>
      Integrable.bdd_mul (c := C) (D.lexpStopSig_integrable K (D.lexp_X2_PM hs0 htT) hst n j)
        hWm.aestronglyMeasurable (Filter.Eventually.of_forall hb)
    have hb2 : ∀ ω, ‖2 * W ω * D.lexpN s t K n i ω‖ ≤ 2 * C * K := fun ω => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
      have := D.lexp_bound K hst hK ω (lexpG s t n i) (lexpG_mem hst n i).1
      have h0 : 0 ≤ C := (abs_nonneg _).trans (hC ω)
      have := mul_le_mul (hC ω) this (abs_nonneg _) h0
      unfold lexpN; linarith
    have hI1 : ∀ j, Integrable (fun ω => 2 * W ω * D.lexpN s t K n i ω *
        D.lexpX1 s (min (lexpG s t n j) (D.lexpSig s t K ω)) ω) Q := fun j =>
      Integrable.bdd_mul (c := 2 * C * K)
        (D.lexpStopSig_integrable K (D.lexp_X1_PM (s := s) (t := t)) hst n j)
        (((stronglyMeasurable_const.mul hWm).mul (hNi.mono (𝓕.le _)))).aestronglyMeasurable
        (Filter.Eventually.of_forall hb2)
    have e : (fun ω => W ω * ((D.lexpN s t K n (i + 1) ω - D.lexpN s t K n i ω) ^ 2 -
        (D.lexpB s t K n (i + 1) ω - D.lexpB s t K n i ω))) = fun ω =>
        W ω * (D.lexpX2 s (min (lexpG s t n (i + 1)) (D.lexpSig s t K ω)) ω -
          D.lexpX2 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω) -
        2 * W ω * D.lexpN s t K n i ω *
          (D.lexpX1 s (min (lexpG s t n (i + 1)) (D.lexpSig s t K ω)) ω -
            D.lexpX1 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω) := by
      funext ω; simp only [lexpN, lexpB, lexpX2]; ring
    have hP1 : Integrable (fun ω =>
        W ω * (D.lexpX2 s (min (lexpG s t n (i + 1)) (D.lexpSig s t K ω)) ω -
          D.lexpX2 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω)) Q :=
      ((hI2 (i + 1)).sub (hI2 i)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
    have hP2 : Integrable (fun ω => 2 * W ω * D.lexpN s t K n i ω *
          (D.lexpX1 s (min (lexpG s t n (i + 1)) (D.lexpSig s t K ω)) ω -
            D.lexpX1 s (min (lexpG s t n i) (D.lexpSig s t K ω)) ω)) Q :=
      ((hI1 (i + 1)).sub (hI1 i)).congr
        (Filter.Eventually.of_forall fun ω => by simp only [Pi.sub_apply]; ring)
    rw [e, integral_sub hP1 hP2, hX2, hX1, sub_zero]
end Loc
section Loc2
variable (D : MD T 𝓕 Q) {s t : ℝ} (K : ℝ)
noncomputable def lexpDel (D : MD T 𝓕 Q) (s t K : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (2 ^ n + 1)).sup' Finset.nonempty_range_add_one
    (fun k => |D.lexpN s t K n (k + 1) ω - D.lexpN s t K n k ω|)
lemma lexpDel_nn (n : ℕ) (ω : Ω) : 0 ≤ D.lexpDel s t K n ω :=
  (abs_nonneg _).trans (Finset.le_sup' (fun k => |D.lexpN s t K n (k + 1) ω -
    D.lexpN s t K n k ω|) (Finset.mem_range.2 (Nat.succ_pos _)))
lemma lexpDel_tendsto (hst : s ≤ t) (ω : Ω) :
    Tendsto (fun n => D.lexpDel s t K n ω) atTop (𝓝 0) := by
  have hY : Continuous (fun v => D.lexpX1 s (min v (D.lexpSig s t K ω)) ω) :=
    (D.lexp_X1_cont s ω).comp (continuous_id.min continuous_const)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc s t) hY.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  have hmesh : Tendsto (fun n : ℕ => (t - s) / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hU⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hmesh).2 ρ hρ)
  refine ⟨N0, fun n hn => ?_⟩
  have hle : D.lexpDel s t K n ω ≤ ε / 2 := by
    unfold lexpDel
    refine Finset.sup'_le _ _ fun k _ => ?_
    have h1 := lexpG_mem hst n (k + 1)
    have h2 := lexpG_mem hst n k
    have hd : dist (lexpG s t n (k + 1)) (lexpG s t n k) < ρ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (lexpG_mono hst n (Nat.le_succ k)))]
      exact (lexpG_step hst n k).trans_lt (hN0 n hn)
    have := hU _ ⟨h1.1, h1.2⟩ _ ⟨h2.1, h2.2⟩ hd
    rw [Real.dist_eq] at this
    exact this.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (D.lexpDel_nn K n ω)]
  linarith
lemma lexp_loc [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hK : 0 ≤ K)
    {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 (D.pr s)] c) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ ω, |c ω| ≤ L) {G : Set Ω} (hG : MeasurableSet[𝓕 (D.pr s)] G) :
    ∫ ω, G.indicator (fun _ => (1:ℝ)) ω * (Real.exp (c ω * D.lexpX1 s (D.lexpSig s t K ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω)) - 1) ∂Q = 0 := by
  set I := ∫ ω, G.indicator (fun _ => (1:ℝ)) ω * (Real.exp (c ω * D.lexpX1 s (D.lexpSig s t K ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω)) - 1) ∂Q with hI
  have hF : ∀ n, ∫ ω, G.indicator (fun _ => (1:ℝ)) ω *
      (lexpF c (D.lexpN s t K n) (D.lexpB s t K n) (2 ^ n) ω - 1) ∂Q = I := by
    intro n
    rw [hI]
    congr 1; funext ω
    simp only [lexpF, lexpN, lexpB, lexpG_top s t n (2 ^ n) le_rfl,
      min_eq_right (D.lexpSig_mem K hst ω).2]
  have hS := D.lexp_S_nn
  set V := D.S * (t - s) with hV
  have hV0 : 0 ≤ V := mul_nonneg hS (sub_nonneg.2 hst)
  set E0 := Real.exp (L * K) with hE0
  set E1 := Real.exp (2 * L * K + L ^ 2 / 2 * V) with hE1
  set M2 := (2 * V + 4 * K ^ 2) * V with hM2
  have hM20 : 0 ≤ M2 := mul_nonneg (by positivity) hV0
  set κ := E0 * (4 * E1 * L ^ 3 / 2) * M2 + E0 * (L * (L ^ 2 / 2) * V) with hκdef
  have hκ : 0 ≤ κ := add_nonneg (mul_nonneg (by positivity) hM20)
    (mul_nonneg (by positivity) (mul_nonneg (by positivity) hV0))
  have hmesh : Tendsto (fun n : ℕ => D.S * ((t - s) / 2 ^ n)) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := t - s)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    simpa using this.const_mul D.S
  have hδlim : Tendsto (fun n => ∫ ω, D.lexpDel s t K n ω ^ 2 ∂Q) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := Q)
      (F := fun n ω => D.lexpDel s t K n ω ^ 2) (f := fun _ => (0:ℝ)) (fun _ => (2 * K) ^ 2)
      (fun n => ?_) (integrable_const _) (fun n => Filter.Eventually.of_forall fun ω => ?_)
      (Filter.Eventually.of_forall fun ω => by
        simpa using (D.lexpDel_tendsto K hst ω).pow 2)
    · simpa using this
    · have H := D.lexp_DS K hs0 hst htT hK n
      exact ((Finset.measurable_range_sup'' (f := fun k ω => |D.lexpN s t K n (k + 1) ω -
        D.lexpN s t K n k ω|) fun k _ => continuous_abs.measurable.comp
          ((H.Nm' (k + 1)).sub (H.Nm' k)).measurable).pow_const 2).aestronglyMeasurable
    · have H := D.lexp_DS K hs0 hst htT hK n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (D.lexpDel_nn K n ω) ?_ 2
      exact Finset.sup'_le _ _ fun k _ => H.dN k ω
  have hbound : ∀ η > 0, |I| ≤ η * κ := by
    intro η hη
    let Φ : ℝ × ℝ → ℝ := fun p =>
      E0 * (4 * E1 * L ^ 3 / (2 * η) + L * (L ^ 2 / 2) * V / (4 * η)) * p.1
      + E0 * (4 * E1 * L ^ 3 * η / 2) * M2
      + E0 * ((4 * E1 * (L ^ 2 / 2) ^ 3 * p.2 * V + (L ^ 2 / 2) ^ 2 * p.2 / 2
        + L * (L ^ 2 / 2) * η) * V)
    have hΦ : Continuous Φ := by fun_prop
    have hn : ∀ n, |I| ≤ Φ (∫ ω, D.lexpDel s t K n ω ^ 2 ∂Q, D.S * ((t - s) / 2 ^ n)) := by
      intro n
      have H := D.lexp_DS K hs0 hst htT hK n
      have hc0 : StronglyMeasurable[(fun i => 𝓕 (D.pr (lexpG s t n i))) 0] c := by
        show StronglyMeasurable[𝓕 (D.pr (lexpG s t n 0))] c
        rw [lexpG_zero]; exact hc
      have hG0 : MeasurableSet[(fun i => 𝓕 (D.pr (lexpG s t n i))) 0] G := by
        show MeasurableSet[𝓕 (D.pr (lexpG s t n 0))] G
        rw [lexpG_zero]; exact hG
      have hδm : StronglyMeasurable (D.lexpDel s t K n) :=
        (Finset.measurable_range_sup'' (f := fun k ω => |D.lexpN s t K n (k + 1) ω -
          D.lexpN s t K n k ω|) fun k _ => continuous_abs.measurable.comp
            ((H.Nm' (k + 1)).sub (H.Nm' k)).measurable).stronglyMeasurable
      have h := H.main hc0 hL0 hL hG0 hδm
        (fun i hi ω => Finset.le_sup' (fun k => |D.lexpN s t K n (k + 1) ω -
          D.lexpN s t K n k ω|) (Finset.mem_range.2 (by omega)))
        (D.lexpDel_nn K n) (fun ω => Finset.sup'_le _ _ fun k _ => H.dN k ω)
        (mul_nonneg hS (div_nonneg (sub_nonneg.2 hst) (by positivity))) hη
      rw [hF n] at h
      exact h
    have hlim : Tendsto (fun n => Φ (∫ ω, D.lexpDel s t K n ω ^ 2 ∂Q, D.S * ((t - s) / 2 ^ n)))
        atTop (𝓝 (Φ (0, 0))) := (hΦ.tendsto _).comp (hδlim.prodMk_nhds hmesh)
    have hΦ0 : Φ (0, 0) = η * κ := by simp only [Φ, hκdef]; ring
    rw [hΦ0] at hlim
    exact ge_of_tendsto' hlim hn
  by_contra hne
  have hpos : 0 < |I| := abs_pos.2 hne
  have h1 := hbound (|I| / (2 * (κ + 1))) (by positivity)
  have h2 : |I| / (2 * (κ + 1)) * κ < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith
end Loc2
section Fin
variable (D : MD T 𝓕 Q) {s t : ℝ} (K : ℝ)
lemma lexpSig_eq_t (hst : s ≤ t) (ω : Ω) (h : ∀ v, s ≤ v → v ≤ t → |D.lexpX1 s v ω| ≤ K) :
    D.lexpSig s t K ω = t := by
  have hρ : ∀ n, D.lexpRho s t K n ω = t := by
    intro n
    have hidx : D.lexpIdx s t K n ω = 2 ^ n := by
      refine le_antisymm (D.lexpIdx_le s t K n ω) ?_
      have hpos : 0 < 2 ^ n := by positivity
      have : 2 ^ n - 1 < D.lexpIdx s t K n ω := by
        rw [D.lexpIdx_lt_iff]
        intro i hi
        exact ⟨by omega, h _ (lexpG_mem hst n i).1 (lexpG_mem hst n i).2⟩
      omega
    unfold lexpRho; rw [hidx]; exact lexpG_top s t n _ le_rfl
  unfold lexpSig
  simp_rw [hρ]
  exact ciInf_const
lemma lexp_Zmeas [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T)
    (hK : 0 ≤ K) {c : Ω → ℝ} (hc : StronglyMeasurable c) :
    StronglyMeasurable (fun ω => Real.exp (c ω * D.lexpX1 s (D.lexpSig s t K ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω))) := by
  have H := D.lexp_DS K hs0 hst htT hK 0
  have hg1 : lexpG s t 0 1 = t := lexpG_top s t 0 1 (by norm_num)
  have e : (fun ω => Real.exp (c ω * D.lexpX1 s (D.lexpSig s t K ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω))) = fun ω =>
      Real.exp (c ω * D.lexpN s t K 0 1 ω - c ω ^ 2 / 2 * D.lexpB s t K 0 1 ω) := by
    funext ω
    simp only [lexpN, lexpB, hg1, min_eq_right (D.lexpSig_mem K hst ω).2]
  rw [e]
  exact Real.continuous_exp.comp_stronglyMeasurable ((hc.mul (H.Nm' 1)).sub
    (((hc.pow 2).measurable.div_const 2).stronglyMeasurable.mul (H.Bm' 1)))
lemma lexp_locK [IsProbabilityMeasure Q] (hs0 : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) (hK : 0 ≤ K)
    {c : Ω → ℝ} (hc : StronglyMeasurable[𝓕 (D.pr s)] c) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ ω, |c ω| ≤ L) {G : Set Ω} (hG : MeasurableSet[𝓕 (D.pr s)] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c ω * D.lexpX1 s (D.lexpSig s t K ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω))) ∂Q = Q G := by
  set F : Ω → ℝ := fun ω => Real.exp (c ω * D.lexpX1 s (D.lexpSig s t K ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω)) with hFdef
  have hFm : StronglyMeasurable F := D.lexp_Zmeas K hs0 hst htT hK (hc.mono (𝓕.le _))
  have hFb : ∀ ω, |F ω| ≤ Real.exp (L * K) := fun ω => by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ?_
    have hσ := D.lexpSig_mem K hst ω
    have h1 := D.lexp_bound K hst hK ω t hst
    rw [min_eq_right hσ.2] at h1
    have h2 := D.lexp_A_mono ω hσ.1
    have h3 : c ω * D.lexpX1 s (D.lexpSig s t K ω) ω ≤ L * K :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hL ω) h1 (abs_nonneg _) hL0)
    have h4 : 0 ≤ c ω ^ 2 / 2 * (D.A (D.lexpSig s t K ω) ω - D.A s ω) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hFi : Integrable F Q := lexp_ib hFm _ hFb
  have hloc : ∫ ω, G.indicator (fun _ => (1:ℝ)) ω * (F ω - 1) ∂Q = 0 :=
    D.lexp_loc K hs0 hst htT hK hc hL0 hL hG
  have hGm : MeasurableSet G := (𝓕.le _) _ hG
  have e : (fun ω => G.indicator (fun _ => (1:ℝ)) ω * (F ω - 1)) =
      fun ω => G.indicator F ω - G.indicator (fun _ => (1:ℝ)) ω := by
    funext ω; by_cases hω : ω ∈ G <;> simp [hω]
  rw [e, integral_sub (hFi.indicator hGm) ((integrable_const (1:ℝ)).indicator hGm),
    integral_indicator hGm, integral_indicator hGm] at hloc
  have h1 : ∫ ω in G, F ω ∂Q = Q.real G := by
    have : ∫ ω in G, (1:ℝ) ∂Q = Q.real G := by simp
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hFi.integrableOn
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le), h1, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top Q G)]
end Fin
theorem lexp [IsProbabilityMeasure Q] (D : MD T 𝓕 Q) (s t : Set.Icc (0 : ℝ) T) (hst : s ≤ t)
    (c : Ω → ℝ) (hc : StronglyMeasurable[𝓕 s] c) (L : ℝ) (hL : ∀ ω, |c ω| ≤ L)
    (G : Set Ω) (hG : MeasurableSet[𝓕 s] G) :
    ∫⁻ ω in G, ENNReal.ofReal (Real.exp (c ω * (D.M t ω - D.M s ω) -
      c ω ^ 2 / 2 * (D.A t ω - D.A s ω))) ∂Q = Q G := by
  have hne := nonempty_of_isProbabilityMeasure Q
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL hne.some)
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have htT : (t : ℝ) ≤ T := t.2.2
  have hst' : (s : ℝ) ≤ t := hst
  have hps : D.pr (s : ℝ) = s := D.lexp_pr_coe s
  have hpt : D.pr (t : ℝ) = t := D.lexp_pr_coe t
  have hc' : StronglyMeasurable[𝓕 (D.pr (s : ℝ))] c := by rw [hps]; exact hc
  have hG' : MeasurableSet[𝓕 (D.pr (s : ℝ))] G := by rw [hps]; exact hG
  have hX1t : ∀ ω, D.lexpX1 s t ω = D.M t ω - D.M s ω := fun ω => by
    simp only [lexpX1, hps, hpt]
  set Z : Ω → ℝ := fun ω => Real.exp (c ω * (D.M t ω - D.M s ω) -
    c ω ^ 2 / 2 * (D.A t ω - D.A s ω)) with hZ
  set Zk : ℕ → Ω → ℝ := fun k ω => Real.exp (c ω * D.lexpX1 s (D.lexpSig s t k ω) ω -
      c ω ^ 2 / 2 * (D.A (D.lexpSig s t k ω) ω - D.A s ω)) with hZk
  have hZkm : ∀ k, StronglyMeasurable (Zk k) := fun k =>
    D.lexp_Zmeas (k : ℝ) hs0 hst' htT k.cast_nonneg (hc.mono (𝓕.le _))
  have hZkI : ∀ k, ∫⁻ ω in G, ENNReal.ofReal (Zk k ω) ∂Q = Q G := fun k =>
    D.lexp_locK (k : ℝ) hs0 hst' htT k.cast_nonneg hc' hL0 hL hG'
  have hev : ∀ ω, ∀ᶠ k in atTop, Zk k ω = Z ω := by
    intro ω
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (s : ℝ) t)
      (D.lexp_X1_cont s ω).continuousOn
    filter_upwards [Filter.eventually_ge_atTop ⌈C⌉₊] with k hk
    have hσ : D.lexpSig s t k ω = t := D.lexpSig_eq_t (k : ℝ) hst' ω fun v hv1 hv2 => by
      have := hC v ⟨hv1, hv2⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans ((Nat.le_ceil C).trans (by exact_mod_cast hk))
    simp only [hZk, hZ, hσ, hX1t]
  have hlim : ∀ ω, Tendsto (fun k => ENNReal.ofReal (Zk k ω)) atTop
      (𝓝 (ENNReal.ofReal (Z ω))) :=
    fun ω => tendsto_const_nhds.congr' ((hev ω).mono fun k hk => by simp only [hk])
  have hup : ∫⁻ ω in G, ENNReal.ofReal (Z ω) ∂Q ≤ Q G := by
    calc ∫⁻ ω in G, ENNReal.ofReal (Z ω) ∂Q =
        ∫⁻ ω in G, liminf (fun k => ENNReal.ofReal (Zk k ω)) atTop ∂Q := by
          refine lintegral_congr fun ω => ?_
          exact ((hlim ω).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ ω in G, ENNReal.ofReal (Zk k ω) ∂Q) atTop :=
          lintegral_liminf_le fun k => ENNReal.measurable_ofReal.comp (hZkm k).measurable
      _ = Q G := by simp_rw [hZkI]; exact liminf_const _
  set V := D.S * ((t : ℝ) - s) with hV
  set e := Real.exp (L ^ 2 * V) with he
  have hsq : ∀ k, ∫⁻ ω in G, ENNReal.ofReal (Zk k ω ^ 2) ∂Q ≤ ENNReal.ofReal e := by
    intro k
    have h2 := D.lexp_locK (k : ℝ) hs0 hst' htT k.cast_nonneg (c := fun ω => 2 * c ω)
      (stronglyMeasurable_const.mul hc') (L := 2 * L) (by positivity)
      (fun ω => by rw [abs_mul, abs_two]; linarith [hL ω]) hG'
    beta_reduce at h2
    have hm2 := D.lexp_Zmeas (k : ℝ) hs0 hst' htT k.cast_nonneg (c := fun ω => 2 * c ω)
      (stronglyMeasurable_const.mul (hc.mono (𝓕.le _)))
    calc ∫⁻ ω in G, ENNReal.ofReal (Zk k ω ^ 2) ∂Q ≤
        ∫⁻ ω in G, ENNReal.ofReal (Real.exp (2 * c ω * D.lexpX1 s (D.lexpSig s t k ω) ω -
          (2 * c ω) ^ 2 / 2 * (D.A (D.lexpSig s t k ω) ω - D.A s ω))) *
            ENNReal.ofReal e ∂Q := by
          refine lintegral_mono fun ω => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          have hσ := D.lexpSig_mem (k : ℝ) hst' ω
          have hB0 : 0 ≤ D.A (D.lexpSig s t k ω) ω - D.A s ω :=
            sub_nonneg.2 (D.lexp_A_mono ω hσ.1)
          have hBV : D.A (D.lexpSig s t k ω) ω - D.A s ω ≤ V :=
            (D.lexp_A_lip ω hσ.1).trans
              (mul_le_mul_of_nonneg_left (by linarith [hσ.2]) D.lexp_S_nn)
          have hc2 : c ω ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hL ω) 2
          have hcB : c ω ^ 2 * (D.A (D.lexpSig s t k ω) ω - D.A s ω) ≤ L ^ 2 * V :=
            mul_le_mul hc2 hBV hB0 (sq_nonneg L)
          simp only [hZk, he]
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by nlinarith)
      _ = Q G * ENNReal.ofReal e := by
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, h2]
      _ ≤ 1 * ENNReal.ofReal e := by gcongr; exact prob_le_one
      _ = ENNReal.ofReal e := one_mul _
  have hmin : ∀ (R : ℝ) k, Measurable (fun ω => ENNReal.ofReal (min (Zk k ω) R)) := fun R k =>
    ENNReal.measurable_ofReal.comp ((hZkm k).measurable.min measurable_const)
  have hlow : ∀ R : ℝ, 0 < R →
      Q G ≤ ∫⁻ ω in G, ENNReal.ofReal (Z ω) ∂Q + ENNReal.ofReal (e / R) := by
    intro R hR
    have hpt : ∀ k ω, ENNReal.ofReal (Zk k ω) ≤ ENNReal.ofReal (min (Zk k ω) R) +
        ENNReal.ofReal (Zk k ω ^ 2) * ENNReal.ofReal (1 / R) := by
      intro k ω
      have hZ0 : 0 < Zk k ω := Real.exp_pos _
      rw [← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_add (le_min hZ0.le hR.le) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rcases le_total (Zk k ω) R with h | h
      · rw [min_eq_left h]
        have : 0 ≤ Zk k ω ^ 2 * (1 / R) := by positivity
        linarith
      · rw [min_eq_right h]
        have : Zk k ω ≤ Zk k ω ^ 2 * (1 / R) := by
          rw [mul_one_div, le_div_iff₀ hR]; nlinarith
        linarith
    have hk : ∀ k, Q G ≤ ∫⁻ ω in G, ENNReal.ofReal (min (Zk k ω) R) ∂Q +
        ENNReal.ofReal (e / R) := by
      intro k
      calc Q G = ∫⁻ ω in G, ENNReal.ofReal (Zk k ω) ∂Q := (hZkI k).symm
        _ ≤ ∫⁻ ω in G, (ENNReal.ofReal (min (Zk k ω) R) +
            ENNReal.ofReal (Zk k ω ^ 2) * ENNReal.ofReal (1 / R)) ∂Q := lintegral_mono (hpt k)
        _ = ∫⁻ ω in G, ENNReal.ofReal (min (Zk k ω) R) ∂Q +
            (∫⁻ ω in G, ENNReal.ofReal (Zk k ω ^ 2) ∂Q) * ENNReal.ofReal (1 / R) := by
            rw [lintegral_add_left (hmin R k), lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∫⁻ ω in G, ENNReal.ofReal (min (Zk k ω) R) ∂Q +
            ENNReal.ofReal e * ENNReal.ofReal (1 / R) := by gcongr; exact hsq k
        _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_one_div]
    have hdct : Tendsto (fun k => ∫⁻ ω in G, ENNReal.ofReal (min (Zk k ω) R) ∂Q) atTop
        (𝓝 (∫⁻ ω in G, ENNReal.ofReal (min (Z ω) R) ∂Q)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal R)
        (fun k => hmin R k) (fun k => Filter.Eventually.of_forall fun ω =>
          ENNReal.ofReal_le_ofReal (min_le_right _ _)) ?_
        (Filter.Eventually.of_forall fun ω => ?_)
      · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      · exact tendsto_const_nhds.congr' ((hev ω).mono fun k hk => by simp only [hk])
    have h1 := ge_of_tendsto' (hdct.add tendsto_const_nhds) hk
    exact h1.trans (add_le_add (lintegral_mono fun ω =>
      ENNReal.ofReal_le_ofReal (min_le_left _ _)) le_rfl)
  refine le_antisymm hup ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have he0 : e ≠ 0 := (Real.exp_pos _).ne'
  have hε' : (ε : ℝ) ≠ 0 := by exact_mod_cast hε.ne'
  have hR : 0 < e / ε := div_pos (Real.exp_pos _) (by exact_mod_cast hε)
  have := hlow (e / ε) hR
  have hee : e / (e / ε) = ε := by field_simp
  rw [hee, ENNReal.ofReal_coe_nnreal] at this
  exact this
end MD
end DRS


