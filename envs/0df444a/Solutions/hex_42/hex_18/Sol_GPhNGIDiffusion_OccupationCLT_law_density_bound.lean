-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.law_density_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:17:59.102389+00:00
-- url     : https://prove2.me/submissions/131cee4e-2603-4c1b-b937-f1c79c05d698

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_42.hex_9f.Thm_GPhNGIDiffusion_OccupationCLT_markov_property
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_c4.hex_92.Thm_GPhNGIDiffusion_OccupationCLT_lemma_A_1_moments


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.AdaptedWork

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Grid times `t_k = k t / N`. -/
noncomputable def tk (t : ℝ≥0) (N k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (N : ℝ≥0)

/-- The Euler scheme on the grid `t_k = k t/N`. -/
noncomputable def euler (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d)
    (x : E d) (t : ℝ≥0) (N : ℕ) : ℕ → Ω → E d
  | 0 => fun ω => x + mat σ (B 0 ω)
  | k + 1 => fun ω => euler b σ B x t N k ω + ((t : ℝ) / N) • b (euler b σ B x t N k ω)
      + mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)

lemma tk_le (t : ℝ≥0) (N k : ℕ) (hk : k ≤ N) : tk t N k ≤ t := by
  unfold tk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_iff₀ (by exact_mod_cast hN)]
    calc (k : ℝ≥0) * t ≤ (N : ℝ≥0) * t := by gcongr
      _ = t * N := mul_comm _ _

lemma coe_tk (t : ℝ≥0) (N k : ℕ) : ((tk t N k : ℝ≥0) : ℝ) = k * (t : ℝ) / N := by
  simp [tk]

/-- The natural past σ-algebra. -/
abbrev past (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance

lemma measurable_B_past (B : ℝ≥0 → Ω → E d) (t r : ℝ≥0) (hr : r ≤ t) :
    Measurable[past B t] (B r) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun r : Set.Iic t => MeasurableSpace.comap (B r.1) inferInstance) ⟨r, hr⟩

lemma measurable_euler (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → E d) (x : E d) (t : ℝ≥0) (N : ℕ) :
    ∀ k, k ≤ N → Measurable[past B t] (euler b σ B x t N k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact measurable_const.add ((mat σ).continuous.measurable.comp
      (measurable_B_past B t 0 (by positivity)))
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hB1 := measurable_B_past B t _ (tk_le t N (k + 1) hk)
    have hB0 := measurable_B_past B t _ (tk_le t N k (by omega))
    have hbm : Measurable b := hb.measurable
    have hσ : Measurable (mat σ) := (mat σ).continuous.measurable
    have h2 : Measurable[past B t] (fun ω => b (euler b σ B x t N k ω)) := hbm.comp h1
    have h3 : Measurable[past B t] (fun ω => ((t : ℝ) / N) • b (euler b σ B x t N k ω)) :=
      (continuous_const_smul ((t : ℝ) / N)).measurable.comp h2
    have h4 : Measurable[past B t] (fun ω => B (tk t N (k + 1)) ω - B (tk t N k) ω) :=
      hB1.sub hB0
    have h5 : Measurable[past B t] (fun ω => mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) :=
      hσ.comp h4
    have h6 := (h1.add h3).add h5
    exact h6

lemma lip_cont (b : E d → E d) (L : ℝ) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖) :
    Continuous b := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => hb z y) ?_
  have : Tendsto (fun z : E d => L * ‖z - y‖) (𝓝 y) (𝓝 (L * ‖y - y‖)) :=
    (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).tendsto y
  simpa using this

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε) :
    ∀ k, k ≤ N → ‖X x (tk t N k) ω - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  obtain ⟨hXc, hXe⟩ := hX x ω
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (X x s.toNNReal ω)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := X x (tk t N k) ω - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : X x (tk t N (k + 1)) ω - X x (tk t N k) ω =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : X x (tk t N (k + 1)) ω - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : X x (tk t N (k + 1)) ω = X x (tk t N k) ω +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (X x r.toNNReal ω) - b Y‖ ≤ L * ‖X x r.toNNReal ω - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖X x r.toNNReal ω - Y‖ = ‖(X x r.toNNReal ω - X x (tk t N k) ω) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖X x r.toNNReal ω - X x (tk t N k) ω‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (X x t ω)) := by
  obtain ⟨hXc, -⟩ := hX x ω
  have hc : ContinuousOn (fun s : ℝ => X x s.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : X x (tk t N k) ω = X x ((k * (t : ℝ) / N).toNNReal) ω := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error b L hL hb σ B X hX x ω t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖X x t ω - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith

/-- Adaptedness: `X^x_t` is measurable with respect to the natural past `σ(B_r : r ≤ t)`. -/
theorem solution_adapted (b : E d → E d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (t : ℝ≥0) :
    Measurable[past B t] (X x t) := by
  have hb' : ∀ y z, ‖b y - b z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y z => hb.norm_sub_le y z
  letI : MeasurableSpace Ω := past B t
  refine measurable_of_tendsto_metrizable (f := fun N => euler b σ B x t N N) (g := X x t)
    (fun N => ?_) ?_
  · exact measurable_euler b hb.continuous σ B x t N N le_rfl
  · rw [tendsto_pi_nhds]
    intro ω
    exact euler_tendsto b K K.2 hb' σ B X hX x ω t

end GPhNGIDiffusion.OccupationCLT.AdaptedWork


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.AdaptedWork

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error1 (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (x : E d) (ω : Ω) (z : ℝ≥0 → E d)
    (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (B t ω)) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖z r.toNNReal - z (tk t N k)‖ ≤ ε) :
    ∀ k, k ≤ N → ‖z (tk t N k) - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  have hXc := hzc
  have hXe := hze
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (z s.toNNReal)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := z (tk t N k) - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : z (tk t N (k + 1)) - z (tk t N k) =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (z r.toNNReal)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : z (tk t N (k + 1)) - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : z (tk t N (k + 1)) = z (tk t N k) +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (z r.toNNReal)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (z r.toNNReal) - b Y‖ ≤ L * ‖z r.toNNReal - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖z r.toNNReal - Y‖ = ‖(z r.toNNReal - z (tk t N k)) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖z r.toNNReal - z (tk t N k)‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto1 (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (x : E d) (ω : Ω) (z : ℝ≥0 → E d)
    (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (B t ω)) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (z t)) := by
  have hXc := hzc
  have hc : ContinuousOn (fun s : ℝ => z s.toNNReal) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖z r.toNNReal - z (tk t N k)‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : z (tk t N k) = z ((k * (t : ℝ) / N).toNNReal) := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error1 b L hL hb σ B x ω z hzc hze t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖z t - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith


/-! ### The solution map on path space -/

abbrev Path (d : ℕ) := ℝ≥0 → E d

/-- Evaluation process on `E d × Path d`. -/
def evB : ℝ≥0 → E d × Path d → E d := fun t p => p.2 t

lemma measurable_evB (t : ℝ≥0) : Measurable (evB (d := d) t) :=
  (measurable_pi_apply t).comp measurable_snd

lemma measurable_euler_joint (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ≥0) (N : ℕ) : ∀ k, Measurable (fun p : E d × Path d => euler b σ evB p.1 s N k p) := by
  intro k
  induction k with
  | zero =>
    show Measurable (fun p : E d × Path d => p.1 + mat σ (evB 0 p))
    exact measurable_fst.add ((mat σ).continuous.measurable.comp (measurable_evB 0))
  | succ k ih =>
    show Measurable (fun p : E d × Path d => euler b σ evB p.1 s N k p +
      ((s : ℝ) / N) • b (euler b σ evB p.1 s N k p) +
      mat σ (evB (tk s N (k + 1)) p - evB (tk s N k) p))
    exact (ih.add ((continuous_const_smul ((s : ℝ) / N)).measurable.comp
      (hb.measurable.comp ih))).add ((mat σ).continuous.measurable.comp
      ((measurable_evB _).sub (measurable_evB _)))

/-- The solution map `Φ_s(y, w)`: the limit of the Euler schemes driven by the path `w`. -/
noncomputable def Phi (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0)
    (p : E d × Path d) : E d :=
  limUnder atTop (fun N : ℕ => euler b σ evB p.1 s N N p)

lemma measurable_Phi (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ≥0) : Measurable (Phi b σ s) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun N =>
    (measurable_euler_joint b hb σ s N N).stronglyMeasurable)).measurable

lemma Phi_eq (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (w : Path d) (z : ℝ≥0 → E d) (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t))
    (s : ℝ≥0) : Phi b σ s (y, w) = z s :=
  (euler_tendsto1 b L hL hb σ evB y (y, w) z hzc hze s).limUnder_eq

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma g_lip (M : Model d) : ∀ y z, ‖M.g y - M.g z‖ ≤ M.Cop * ‖y - z‖ := by
  intro y z
  have h := (drift_lipschitz M).1.norm_sub_le y z
  have hc : ((M.Cop.toNNReal : ℝ≥0) : ℝ) = M.Cop := Real.coe_toNNReal _ (by
    unfold Model.Cop; positivity)
  rw [hc] at h; exact h

lemma Cop_nonneg' (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The path of `B` at `ω`. -/
def pathOf (B : ℝ≥0 → Ω → E d) (ω : Ω) : Path d := fun r => B r ω

/-- The shifted increment path `r ↦ B_{t+r} − B_t`. -/
def shiftPath (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) (ω : Ω) : Path d := fun r => B (t + r) ω - B t ω

lemma Phi_flow (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (y : E d) (s : ℝ≥0) (ω : Ω) :
    Phi M.g M.σ s (y, pathOf B ω) = X y s ω :=
  Phi_eq M.g M.Cop (Cop_nonneg' M) (g_lip M) M.σ y (pathOf B ω) (fun r => X y r ω)
    (hsol y ω).1 (fun t => (hsol y ω).2 t) s

lemma shift_eq (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x : E d) (t : ℝ≥0) (ω : Ω) (r : ℝ≥0) :
    X x (t + r) ω = X x t ω + (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) +
      mat M.σ (shiftPath B t ω r) := by
  obtain ⟨hc, he⟩ := hsol x ω
  have hgX : Continuous (fun u : ℝ => M.g (X x u.toNNReal ω)) :=
    (AdaptedWork.lip_cont M.g M.Cop (g_lip M)).comp (hc.comp continuous_real_toNNReal)
  have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
    (b := ((t + r : ℝ≥0) : ℝ)) (c := (t : ℝ)) (hgX.intervalIntegrable _ _)
    (hgX.intervalIntegrable _ _)
  have hcv : (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) =
      ∫ u in (t : ℝ)..((t + r : ℝ≥0) : ℝ), M.g (X x u.toNNReal ω) := by
    have h1 : (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) =
        ∫ u in (0 : ℝ)..(r : ℝ), M.g (X x ((t : ℝ) + u).toNNReal ω) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg r)] at hu; exact hu.1
      congr 2
      show t + u.toNNReal = ((t : ℝ) + u).toNNReal
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ hu0]
      exact (Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg t) hu0)).symm
    rw [h1, intervalIntegral.integral_comp_add_left (fun u => M.g (X x u.toNNReal ω)) (t : ℝ)]
    simp
  rw [hcv, he (t + r), he t, shiftPath, map_sub, ← key]
  abel

lemma Phi_shift (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x : E d) (t s : ℝ≥0) (ω : Ω) :
    Phi M.g M.σ s (X x t ω, shiftPath B t ω) = X x (t + s) ω := by
  refine Phi_eq M.g M.Cop (Cop_nonneg' M) (g_lip M) M.σ (X x t ω) (shiftPath B t ω)
    (fun r => X x (t + r) ω) ?_ (fun r => shift_eq M B X hsol x t ω r) s
  exact (hsol x ω).1.comp (continuous_const.add continuous_id)

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The solution flow is Lipschitz in the initial condition: `|X^x_t − X^y_t| ≤ |x−y| e^{C_op t}`. -/
lemma flow_lip (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x y : E d) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    ‖X x T.toNNReal ω - X y T.toNNReal ω‖ ≤ ‖x - y‖ * Real.exp (M.Cop * T) := by
  have hlip := (drift_lipschitz M).1
  have hL := Cop_nonneg M
  set u : ℝ → ℝ := fun s => ‖X x s.toNNReal ω - X y s.toNNReal ω‖ with hu
  have hcx : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  have hcy : Continuous fun s : ℝ => X y s.toNNReal ω := (hsol y ω).1.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hcx.sub hcy)
  have hgc : Continuous M.g := hlip.continuous
  refine gronwall_int (α := fun _ => ‖x - y‖) hL huc (fun _ _ _ _ _ => le_rfl) ?_ T hT
  intro s hs
  have hsx := (hsol x ω).2 s.toNNReal
  have hsy := (hsol y ω).2 s.toNNReal
  rw [Real.coe_toNNReal s hs] at hsx hsy
  have hix : IntervalIntegrable (fun r : ℝ => M.g (X x r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcx).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun r : ℝ => M.g (X y r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcy).intervalIntegrable _ _
  have hdiff : X x s.toNNReal ω - X y s.toNNReal ω = (x - y) +
      ∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω)) := by
    rw [hsx, hsy, intervalIntegral.integral_sub hix hiy]; abel
  have hbound : ‖∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω))‖ ≤
      M.Cop * ∫ r in (0 : ℝ)..s, u r := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hgc.comp hcx).sub (hgc.comp hcy))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => ?_
    have := hlip.norm_sub_le (X x r.toNNReal ω) (X y r.toNNReal ω)
    rwa [Real.coe_toNNReal _ hL] at this
  show u s ≤ ‖x - y‖ + M.Cop * ∫ r in (0 : ℝ)..s, u r
  simp only [hu]
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

lemma flow_cont (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (t : ℝ≥0) (ω : Ω) : Continuous fun x => X x t ω := by
  have h : ∀ x y, dist (X x t ω) (X y t ω) ≤ (Real.exp (M.Cop * t)).toNNReal * dist x y := by
    intro x y
    have := flow_lip M B X hsol x y ω t t.2
    rw [Real.toNNReal_coe] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  exact (LipschitzWith.of_dist_le_mul h).continuous

lemma joint_meas (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s)) (t : ℝ≥0) :
    Measurable (fun p : E d × Ω => X p.1 t p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X x t ω)
    (fun ω => flow_cont M B X hsol t ω) (fun x => hXm x t)
  exact h

/-- Function-level invariance: `∫ E h(X^y_t) μ(dy) = ∫ h dμ` for measurable `h ≥ 0`. -/
lemma invariant_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (t : ℝ≥0) (hjoint : Measurable (fun p : E d × Ω => X p.1 t p.2))
    (μ : Measure (E d)) (hμ : IsInvariant P X μ) (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, h y ∂μ := by
  have hXm : ∀ y, Measurable (X y t) := fun y => hjoint.comp measurable_prodMk_left
  set κ : E d → Measure (E d) := fun y => P.map (X y t) with hκdef
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : E d × Ω | X p.1 t p.2 ∈ A} := hjoint hA
    have h1 : Measurable fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) :=
      measurable_measure_prodMk_left hS
    have h2 : (fun y => κ y A) = fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) := by
      funext y
      simp only [hκdef]
      rw [Measure.map_apply (hXm y) hA]
      rfl
    rw [h2]; exact h1
  have hbind : μ.bind κ = μ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable]
    simp only [hκdef]
    simp_rw [Measure.map_apply (hXm _) hA]
    exact hμ t A hA
  calc ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, ∫⁻ z, h z ∂(κ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        simp only [hκdef]
        rw [lintegral_map hh (hXm y)]
    _ = ∫⁻ z, h z ∂(μ.bind κ) := (Measure.lintegral_bind hκ.aemeasurable hh.aemeasurable).symm
    _ = ∫⁻ y, h y ∂μ := by rw [hbind]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Picard iterates for `u t = y + ∫₀ᵗ b(u s + F s) ds`. -/
noncomputable def pic (b : E d → E d) (F : ℝ → E d) (y : E d) : ℕ → ℝ → E d
  | 0 => fun _ => y
  | k + 1 => fun t => y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)

lemma pic_cont (b : E d → E d) (hb : Continuous b) (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∀ k, Continuous (pic b F y k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a c => (hb.comp (ih.add hF)).intervalIntegrable a c) 0)

lemma pic_diff (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) (n M₀ : ℝ)
    (hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀) :
    ∀ k : ℕ, ∀ t ∈ Icc 0 n,
      ‖pic b F y (k + 1) t - pic b F y k t‖ ≤ M₀ * L ^ k * t ^ (k + 1) / (k + 1).factorial := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [pic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => b (y + F s)) (C := M₀) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans ht.2⟩)
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  | succ k ih =>
    intro t ht
    have e : pic b F y (k + 1 + 1) t - pic b F y (k + 1) t =
        ∫ s in (0:ℝ)..t, (b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)) := by
      have i1 : IntervalIntegrable (fun s => b (pic b F y (k + 1) s + F s)) volume 0 t :=
        (hb.comp ((hpc (k + 1)).add hF)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
        (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2]
      show (y + ∫ s in (0:ℝ)..t, b (pic b F y (k + 1) s + F s)) -
        (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) = _
      abel
    rw [e]
    have hbound : ∀ s ∈ Ioc (0:ℝ) t,
        ‖b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)‖ ≤
          L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) := by
      intro s hs
      refine (hbL _ _).trans ?_
      rw [add_sub_add_right_eq_sub]
      exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans ht.2⟩) hL
    have hgi : IntervalIntegrable
        (fun s : ℝ => L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial)) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul (continuous_pow (k + 1))).div_const
        _)).intervalIntegrable 0 t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
      (Eventually.of_forall fun s hs => hbound s hs) hgi
    refine h1.trans (le_of_eq ?_)
    have e2 : ∫ s in (0:ℝ)..t, L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) =
        L * M₀ * L ^ k / (k + 1).factorial * ∫ s in (0:ℝ)..t, s ^ (k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s; ring
    rw [e2, integral_pow]
    have hf : ((k + 1 + 1).factorial : ℝ) = (k + 2) * (k + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf]
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Existence of a global solution of `u t = y + ∫₀ᵗ b(u s + F s) ds` on `[0, ∞)`. -/
lemma exists_fixed (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∃ u : ℝ → E d, (∀ n : ℝ, ContinuousOn u (Icc 0 n)) ∧
      ∀ t : ℝ, 0 ≤ t → u t = y + ∫ s in (0:ℝ)..t, b (u s + F s) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  -- uniform bounds on `[0, n]`
  have key : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∃ v : E d, Tendsto (fun k => pic b F y k t) atTop (𝓝 v) ∧
        ∀ k, dist (pic b F y k t) v ≤ δ k := by
    intro n hn
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := n)).exists_bound_of_continuousOn
      ((hb.comp (continuous_const.add hF)).continuousOn)
    set M₀ := max M₁ 0 with hM₀
    have hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀ := fun s hs => (hM₁ s hs).trans (le_max_left _ _)
    have hM0 : 0 ≤ M₀ := le_max_right _ _
    set D : ℕ → ℝ := fun k => M₀ * n * ((L * n) ^ k / k.factorial) with hD
    have hDs : Summable D := (Real.summable_pow_div_factorial (L * n)).mul_left (M₀ * n)
    have hstep : ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (pic b F y (k + 1) t) ≤ D k := by
      intro t ht k
      rw [dist_comm, dist_eq_norm]
      refine (pic_diff b L hL hbL F hF y n M₀ hM k t ht).trans ?_
      simp only [hD]
      have h1 : t ^ (k + 1) ≤ n ^ (k + 1) := pow_le_pow_left₀ ht.1 ht.2 _
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
      have h3 : (0:ℝ) < k.factorial := by positivity
      rw [mul_pow, div_le_iff₀ (by positivity)]
      calc M₀ * L ^ k * t ^ (k + 1) ≤ M₀ * L ^ k * n ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_left h1; positivity
        _ = M₀ * n * (L ^ k * n ^ k / k.factorial) * k.factorial := by
            field_simp; ring
        _ ≤ M₀ * n * (L ^ k * n ^ k / k.factorial) * (k + 1).factorial := by
            apply mul_le_mul_of_nonneg_left h2; positivity
    refine ⟨fun k => ∑' m, D (k + m), ?_, fun t ht => ?_⟩
    · have := tendsto_sum_nat_add D
      simpa only [add_comm] using this
    · have hc : CauchySeq (fun k => pic b F y k t) := cauchySeq_of_dist_le_of_summable D (hstep t ht) hDs
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨v, hv, fun k => dist_le_tsum_of_dist_le_of_tendsto D (hstep t ht) hDs hv k⟩
  -- the limit
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => pic b F y k t) atTop
      (𝓝 (limUnder atTop (fun k => pic b F y k t))) := by
    intro t ht
    obtain ⟨δ, -, hδ⟩ := key t ht
    obtain ⟨v, hv, -⟩ := hδ t ⟨ht, le_rfl⟩
    exact tendsto_nhds_limUnder ⟨v, hv⟩
  set u : ℝ → E d := fun t => limUnder atTop (fun k => pic b F y k t) with hu
  have hunif : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (u t) ≤ δ k := by
    intro n hn
    obtain ⟨δ, hδ0, hδ⟩ := key n hn
    refine ⟨δ, hδ0, fun t ht k => ?_⟩
    obtain ⟨v, hv, hvk⟩ := hδ t ht
    have : u t = v := tendsto_nhds_unique (hlim t ht.1) hv
    rw [this]; exact hvk k
  have hcont : ∀ n : ℝ, ContinuousOn u (Icc 0 n) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
    obtain ⟨δ, hδ0, hδ⟩ := hunif n hn
    have hU : TendstoUniformlyOn (fun k => pic b F y k) u atTop (Icc 0 n) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_order.1 hδ0).2 ε hε] with k hk t ht
      rw [dist_comm]; exact lt_of_le_of_lt (hδ t ht k) hk
    exact hU.continuousOn (Frequently.of_forall fun k => (hpc k).continuousOn)
  refine ⟨u, hcont, fun t ht => ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := hunif t ht
  have hA : Tendsto (fun k => pic b F y (k + 1) t) atTop (𝓝 (u t)) :=
    (hlim t ht).comp (tendsto_add_atTop_nat 1)
  have hint_u : IntervalIntegrable (fun s => b (u s + F s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hb.comp_continuousOn ((hcont t).add hF.continuousOn)
  have hB : Tendsto (fun k => pic b F y (k + 1) t) atTop
      (𝓝 (y + ∫ s in (0:ℝ)..t, b (u s + F s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s))‖ ≤
        L * δ k * t := by
      intro k
      have e : pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s)) =
          ∫ s in (0:ℝ)..t, (b (pic b F y k s + F s) - b (u s + F s)) := by
        have i1 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
          (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub i1 hint_u]
        show (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) - _ = _
        abel
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => b (pic b F y k s + F s) - b (u s + F s)) (C := L * δ k) (fun s hs => by
          rw [uIoc_of_le ht] at hs
          refine (hbL _ _).trans ?_
          rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hδ s ⟨hs.1.le, hs.2⟩ k) hL)
      rwa [sub_zero, abs_of_nonneg ht] at this
    refine squeeze_zero (fun k => norm_nonneg _) hle ?_
    have := (hδ0.const_mul L).mul_const t
    simpa using this
  exact tendsto_nhds_unique hA hB

/-- Global existence of a continuous solution of `z t = y + ∫₀ᵗ b(z s) ds + σ w t` for every
continuous driving path `w`. -/
theorem exists_sol (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (w : ℝ≥0 → E d) (hw : Continuous w) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t) := by
  set F : ℝ → E d := fun s => mat σ (w s.toNNReal) with hF
  have hFc : Continuous F := (mat σ).continuous.comp (hw.comp continuous_real_toNNReal)
  obtain ⟨u, hu, hue⟩ := exists_fixed b L hL hbL F hFc y
  refine ⟨fun t => u t + mat σ (w t), ?_, fun t => ?_⟩
  · refine Continuous.add ?_ ((mat σ).continuous.comp hw)
    rw [continuous_iff_continuousAt]
    intro t₀
    have h1 : ContinuousOn (fun t : ℝ≥0 => u t) (Iic (t₀ + 1)) := by
      refine (hu ((t₀ : ℝ) + 1)).comp NNReal.continuous_coe.continuousOn ?_
      intro t ht
      exact ⟨t.2, by have : t ≤ t₀ + 1 := ht; exact_mod_cast this⟩
    exact h1.continuousAt (Iic_mem_nhds (lt_add_one t₀))
  · simp only
    rw [hue t t.2]
    congr 2
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    have hs0 : 0 ≤ s := by rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; exact hs.1
    simp only [hF, Real.coe_toNNReal _ hs0]

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.AdaptedWork
  GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ}

/-- The Euler scheme up to time `T` only sees the path on `[0, T]`. -/
lemma euler_local (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (T : ℝ≥0) (N : ℕ)
    (p q : Path d) (h : ∀ t ≤ T, p t = q t) :
    ∀ k ≤ N, euler b σ evB y T N k (y, p) = euler b σ evB y T N k (y, q) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [euler, evB]
    rw [h 0 (by positivity)]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    simp only [euler, evB] at ih' ⊢
    rw [ih', h _ (tk_le T N (k + 1) hk), h _ (tk_le T N k (by omega))]

lemma Phi_local (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (T : ℝ≥0)
    (p q : Path d) (h : ∀ t ≤ T, p t = q t) : Phi b σ T (y, p) = Phi b σ T (y, q) := by
  unfold Phi
  congr 1
  funext N
  exact euler_local b σ y T N p q h N le_rfl

/-- For a continuous driving path, `Phi` is the solution map. -/
lemma Phi_spec (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (p : Path d) (hp : Continuous p) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      (∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (p t)) ∧
      ∀ s, Phi b σ s (y, p) = z s := by
  obtain ⟨z, hz, hze⟩ := exists_sol b L hL hbL σ p hp y
  exact ⟨z, hz, hze, fun s => Phi_eq b L hL hbL σ y p z hz hze s⟩

/-- Grönwall perturbation estimate for two driving paths. -/
lemma pert (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (p q : Path d) (y : E d) (S : ℝ)
    (z₁ z₂ : ℝ≥0 → E d) (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (he₁ : ∀ t : ℝ≥0, z₁ t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z₁ s.toNNReal)) + mat σ (p t))
    (he₂ : ∀ t : ℝ≥0, z₂ t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z₂ s.toNNReal)) + mat σ (q t))
    (hS : ∀ t, ‖p t - q t‖ ≤ S) (T : ℝ≥0) :
    ‖z₁ T - z₂ T - mat σ (p T - q T)‖ ≤ L * T * (‖mat σ‖ * S * Real.exp (L * T)) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  set u : ℝ → ℝ := fun s => ‖z₁ s.toNNReal - z₂ s.toNNReal‖ with hu
  have hc₁ : Continuous fun s : ℝ => z₁ s.toNNReal := hz₁.comp continuous_real_toNNReal
  have hc₂ : Continuous fun s : ℝ => z₂ s.toNNReal := hz₂.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hc₁.sub hc₂)
  have hdiff : ∀ s : ℝ, 0 ≤ s → z₁ s.toNNReal - z₂ s.toNNReal - mat σ (p s.toNNReal - q s.toNNReal) =
      ∫ r in (0 : ℝ)..s, (b (z₁ r.toNNReal) - b (z₂ r.toNNReal)) := by
    intro s hs
    have h1 := he₁ s.toNNReal
    have h2 := he₂ s.toNNReal
    rw [Real.coe_toNNReal s hs] at h1 h2
    have i1 : IntervalIntegrable (fun r : ℝ => b (z₁ r.toNNReal)) volume 0 s :=
      (hb.comp hc₁).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r : ℝ => b (z₂ r.toNNReal)) volume 0 s :=
      (hb.comp hc₂).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, map_sub]
    rw [h1, h2]
    abel
  have hint : ∀ s : ℝ, 0 ≤ s → ‖∫ r in (0 : ℝ)..s, (b (z₁ r.toNNReal) - b (z₂ r.toNNReal))‖ ≤
      L * ∫ r in (0 : ℝ)..s, u r := by
    intro s hs
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hb.comp hc₁).sub (hb.comp hc₂))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => hbL _ _
  have hσ : ∀ t : ℝ≥0, ‖mat σ (p t - q t)‖ ≤ ‖mat σ‖ * S := fun t =>
    ((mat σ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS t) (norm_nonneg _))
  have hgr : ∀ s : ℝ, 0 ≤ s → u s ≤ ‖mat σ‖ * S * Real.exp (L * s) := by
    intro s hs
    refine IM4.gronwall_int (α := fun _ => ‖mat σ‖ * S) hL huc (fun _ _ _ _ _ => le_rfl) ?_ s hs
    intro r hr
    have e : z₁ r.toNNReal - z₂ r.toNNReal = mat σ (p r.toNNReal - q r.toNNReal) +
        ∫ v in (0 : ℝ)..r, (b (z₁ v.toNNReal) - b (z₂ v.toNNReal)) := by
      rw [← hdiff r hr]; abel
    show ‖z₁ r.toNNReal - z₂ r.toNNReal‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hσ _) (hint r hr))
  have hT := hdiff T T.2
  rw [Real.toNNReal_coe] at hT
  rw [hT]
  refine (hint T T.2).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  have hmono : ∀ r ∈ Icc (0:ℝ) T, u r ≤ ‖mat σ‖ * S * Real.exp (L * T) := by
    intro r hr
    refine (hgr r hr.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hL)
  calc ∫ r in (0:ℝ)..T, u r ≤ ∫ r in (0:ℝ)..T, ‖mat σ‖ * S * Real.exp (L * T) :=
        intervalIntegral.integral_mono_on T.2 (huc.intervalIntegrable _ _)
          intervalIntegrable_const hmono
    _ = T * (‖mat σ‖ * S * Real.exp (L * T)) := by simp; ring

/-- A Lipschitz perturbation of a linear isomorphism is a bi-Lipschitz bijection. -/
lemma bilip (A : E d ≃L[ℝ] E d) (ψ : E d → E d) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε * ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2)
    (hψ : ∀ z z', ‖ψ z - ψ z' - A (z - z')‖ ≤ ε * ‖z - z'‖) :
    (∀ z z', ‖ψ z - ψ z'‖ ≤ (‖(A : E d →L[ℝ] E d)‖ + ε) * ‖z - z'‖) ∧
    (∀ z z', ‖z - z'‖ ≤ 2 * ‖(A.symm : E d →L[ℝ] E d)‖ * ‖ψ z - ψ z'‖) ∧
    Function.Surjective ψ := by
  set κ := ‖(A.symm : E d →L[ℝ] E d)‖ with hκ
  have hκ0 : 0 ≤ κ := norm_nonneg _
  refine ⟨fun z z' => ?_, fun z z' => ?_, fun y => ?_⟩
  · have h1 : ‖A (z - z')‖ ≤ ‖(A : E d →L[ℝ] E d)‖ * ‖z - z'‖ :=
      (A : E d →L[ℝ] E d).le_opNorm _
    calc ‖ψ z - ψ z'‖ = ‖(ψ z - ψ z' - A (z - z')) + A (z - z')‖ := by abel_nf
      _ ≤ ε * ‖z - z'‖ + ‖(A : E d →L[ℝ] E d)‖ * ‖z - z'‖ :=
          (norm_add_le _ _).trans (add_le_add (hψ z z') h1)
      _ = (‖(A : E d →L[ℝ] E d)‖ + ε) * ‖z - z'‖ := by ring
  · have h1 : ‖z - z'‖ ≤ κ * ‖A (z - z')‖ := by
      have := (A.symm : E d →L[ℝ] E d).le_opNorm (A (z - z'))
      simpa using this
    have h2 : ‖A (z - z')‖ ≤ ‖ψ z - ψ z'‖ + ε * ‖z - z'‖ := by
      have : A (z - z') = (ψ z - ψ z') - (ψ z - ψ z' - A (z - z')) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hψ z z'))
    have h3 : ‖z - z'‖ ≤ κ * ‖ψ z - ψ z'‖ + 1 / 2 * ‖z - z'‖ := by
      calc ‖z - z'‖ ≤ κ * (‖ψ z - ψ z'‖ + ε * ‖z - z'‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
        _ = κ * ‖ψ z - ψ z'‖ + ε * κ * ‖z - z'‖ := by ring
        _ ≤ κ * ‖ψ z - ψ z'‖ + 1 / 2 * ‖z - z'‖ := by
            gcongr
    linarith
  · -- contraction `Φ z = z − A⁻¹ (ψ z − y)`
    set Φ : E d → E d := fun z => z - A.symm (ψ z - y) with hΦ
    have hcon : ContractingWith (1 / 2 : ℝ≥0) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have e : Φ z - Φ z' = -(A.symm (ψ z - ψ z' - A (z - z'))) := by
        simp only [hΦ, map_sub, ContinuousLinearEquiv.symm_apply_apply]; abel
      rw [e, norm_neg]
      calc ‖A.symm (ψ z - ψ z' - A (z - z'))‖ ≤ κ * ‖ψ z - ψ z' - A (z - z')‖ :=
            (A.symm : E d →L[ℝ] E d).le_opNorm _
        _ ≤ κ * (ε * ‖z - z'‖) := mul_le_mul_of_nonneg_left (hψ z z') hκ0
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z - z'‖ := by
            push_cast
            nlinarith [norm_nonneg (z - z')]
    have hfix := ContractingWith.fixedPoint_isFixedPt (f := Φ) hcon
    set z₀ := ContractingWith.fixedPoint Φ hcon
    refine ⟨z₀, ?_⟩
    have : A.symm (ψ z₀ - y) = 0 := by
      have h := hfix
      unfold Function.IsFixedPt at h
      simp only [hΦ] at h
      have := congrArg (fun v => z₀ - v) h
      simpa using this
    have := congrArg A this
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
    exact sub_eq_zero.1 this

/-- Lipschitz maps of `ℝᵈ` scale Lebesgue measure by at most `K^d`. -/
lemma vol_image_le (f : E d → E d) (K : ℝ≥0) (hf : LipschitzWith K f) (s : Set (E d)) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ d * volume s := by
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure (E d)) (μH[(d : ℝ)])
  have hH := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) s
  rw [ENNReal.rpow_natCast] at hH
  rw [h]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ ((volume.addHaarScalarFactor μH[(d : ℝ)] : ℝ≥0) : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s) := by gcongr
    _ = _ := by ring

open Matrix in
/-- Uniform ellipticity makes `σ` invertible. -/
lemma sigma_equiv (M : Model d) : ∃ A : E d ≃L[ℝ] E d, ∀ v, A v = mat M.σ v := by
  obtain ⟨c, hc, hell⟩ := M.elliptic
  have hinj : Function.Injective (M.σᵀ).mulVec := by
    intro ξ η h
    have h0 : (M.σᵀ).mulVec (ξ - η) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have := hell (ξ - η)
    have e : (ξ - η) ⬝ᵥ ((M.σ * M.σᵀ) *ᵥ (ξ - η)) =
        ((M.σᵀ) *ᵥ (ξ - η)) ⬝ᵥ ((M.σᵀ) *ᵥ (ξ - η)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [e, h0, dotProduct_zero] at this
    have hpos : 0 ≤ (ξ - η) ⬝ᵥ (ξ - η) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hz : (ξ - η) ⬝ᵥ (ξ - η) = 0 := by nlinarith
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 hz)
  have hu : IsUnit M.σ := (Matrix.isUnit_transpose M.σ).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have h1 : M.σ * M.σ⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have h2 : M.σ⁻¹ * M.σ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mat M.σ) (mat M.σ⁻¹) (fun v => ?_)
    (fun v => ?_), fun v => rfl⟩
  · have := congrArg (fun A => (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v) h2
    simpa [map_mul] using this
  · have := congrArg (fun A => (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v) h1
    simpa [map_mul] using this

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The product of measures with densities has the product density. -/
lemma pi_withDensity_eq {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (hfm : ∀ i, Measurable (f i))
    (hf0 : ∀ i x, 0 ≤ f i x) (hfi : ∀ i, Integrable (f i)) :
    Measure.pi (fun i => (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (f i x))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  haveI : ∀ i, IsFiniteMeasure ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (f i x))) :=
    fun i => isFiniteMeasure_withDensity_ofReal (hfi i).hasFiniteIntegral
  refine Measure.pi_eq (μ := fun i => (volume : Measure ℝ).withDensity
    (fun x => ENNReal.ofReal (f i x))) (fun s hs => ?_)
  have hprod_int : Integrable (fun x : ι → ℝ => ∏ i, (s i).indicator (f i) (x i))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (fun i => (hfi i).indicator (hs i))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have e1 : ∫⁻ x in univ.pi s, ENNReal.ofReal (∏ i, f i (x i)) =
      ∫⁻ x : ι → ℝ, ENNReal.ofReal (∏ i, (s i).indicator (f i) (x i)) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1; funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl (fun i _ => by rw [indicator_of_mem (hx i (mem_univ i))])
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by
        by_contra hc; push_neg at hc; exact hx (fun i _ => hc i)
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)]
      simp
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal (by rw [volume_pi]; exact hprod_int)
    (Eventually.of_forall fun x => Finset.prod_nonneg fun i _ =>
      indicator_nonneg (fun y _ => hf0 i y) _)]
  rw [volume_pi, integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [withDensity_apply _ (hs i), ← ofReal_integral_eq_lintegral_ofReal ((hfi i).integrableOn)
      (Eventually.of_forall fun x => hf0 i x), integral_indicator (hs i)]
  · intro i _
    exact integral_nonneg (fun x => indicator_nonneg (fun y _ => hf0 i y) x)

lemma gauss_pdf_ge (T : ℝ≥0) (R x : ℝ) (hx : |x| ≤ R) :
    gaussianPDFReal 0 T R ≤ gaussianPDFReal 0 T x := by
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.2
  have h1 : x ^ 2 ≤ R ^ 2 := by
    have := sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2
    exact this
  simp only [sub_zero]
  rcases eq_or_ne T 0 with hT | hT
  · rw [hT]; simp
  · have hT' : (0:ℝ) < T := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hT)
    have : (0:ℝ) < 2 * T := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right h1 this.le

/-- The law of `B_T` in coordinates is the product of `N(0, T)` laws. -/
lemma law_coords (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) :
    P.map (fun ω => (B T ω).ofLp) = Measure.pi (fun _ : Fin d => gaussianReal 0 T) := by
  have hmi : ∀ i, Measurable (fun ω => B T ω i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hB.1 T)
  have hind : iIndepFun (fun i ω => B T ω i) P :=
    hB.2.2.2.comp (fun i (p : ℝ≥0 → ℝ) => p T) (fun i => measurable_pi_apply T)
  have := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmi i).aemeasurable)).1 hind
  have e : (fun ω => (B T ω).ofLp) = fun ω i => B T ω i := rfl
  rw [e, this]
  congr 1; funext i
  exact ((hB.2.2.1 i).toIsPreBrownianReal.hasLaw_eval T).map_eq

/-- Lebesgue lower bound for the law of `B_T` on balls. -/
lemma law_lower (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) (hT : 0 < T) (R : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (E d), MeasurableSet S → S ⊆ Metric.closedBall 0 R →
      ENNReal.ofReal c * volume S ≤ P.map (B T) S := by
  set g : ℝ → ℝ := gaussianPDFReal 0 T with hg
  refine ⟨g R ^ d, pow_pos (gaussianPDFReal_pos 0 T R hT.ne') d, fun S hS hSR => ?_⟩
  have hBm : Measurable (B T) := hB.1 T
  have hpi := law_coords P B hB T
  have hgauss : gaussianReal 0 T = (volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (g x)) := gaussianReal_of_var_ne_zero 0 hT.ne'
  have hpw := pi_withDensity_eq (ι := Fin d) (fun _ => g) (fun _ => measurable_gaussianPDFReal 0 T)
    (fun _ x => gaussianPDFReal_nonneg 0 T x) (fun _ => integrable_gaussianPDFReal 0 T)
  rw [← hgauss] at hpw
  set S' : Set (Fin d → ℝ) := (fun x => WithLp.toLp 2 x) ⁻¹' S with hS'
  have hS'm : MeasurableSet S' := (PiLp.volume_preserving_toLp (Fin d)).measurable hS
  have e1 : P.map (B T) S = P.map (fun ω => (B T ω).ofLp) S' := by
    rw [Measure.map_apply hBm hS, Measure.map_apply (by fun_prop) hS'm]
    rfl
  have e2 : volume S = volume S' :=
    ((PiLp.volume_preserving_toLp (Fin d)).measure_preimage hS.nullMeasurableSet).symm
  rw [e1, e2, hpi, hpw, withDensity_apply _ hS'm, ← setLIntegral_const]
  refine setLIntegral_mono' hS'm (fun x hx => ?_)
  apply ENNReal.ofReal_le_ofReal
  have hpc : g R ^ d = ∏ _i : Fin d, g R := by simp [Finset.prod_const]
  rw [hpc]
  refine Finset.prod_le_prod (fun i _ => gaussianPDFReal_nonneg 0 T R) (fun i _ => ?_)
  apply gauss_pdf_ge
  have hxS : WithLp.toLp 2 x ∈ Metric.closedBall (0 : E d) R := hSR hx
  rw [Metric.mem_closedBall, dist_zero_right] at hxS
  have := PiLp.norm_apply_le (WithLp.toLp 2 x) i
  rw [Real.norm_eq_abs] at this
  exact this.trans hxS

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite linear combinations of a Gaussian process form a Gaussian process. -/
lemma isGP_lincomb {U K : Type*} (P : Measure Ω) (Y : U → Ω → ℝ) (hY : IsGaussianProcess Y P)
    (Z : K → Ω → ℝ)
    (hZ : ∀ k, ∃ (n : ℕ) (u : Fin n → U) (c : Fin n → ℝ), ∀ ω, Z k ω = ∑ m, c m * Y (u m) ω) :
    IsGaussianProcess Z P := by
  classical
  choose n u c hc using hZ
  refine ⟨fun I => ?_⟩
  set G : Finset U := I.biUnion (fun k => Finset.univ.image (u k)) with hG
  have hmem : ∀ k ∈ I, ∀ m, u k m ∈ G := fun k hk m =>
    Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩
  let L : (G → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun k : I =>
    ∑ m : Fin (n k.1), c k.1 m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ)
      ⟨u k.1 m, hmem k.1 k.2 m⟩)
  have h := (hY.hasGaussianLaw G).map_fun L
  have e : (fun ω => I.restrict (Z · ω)) = fun ω => L (G.restrict (Y · ω)) := by
    funext ω
    funext k
    simp only [Finset.restrict, L, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact hc k.1 ω
  rw [e]; exact h

variable {d : ℕ}

/-- The coordinates `(i, t) ↦ B^i_t` of a standard Brownian motion form a Gaussian process. -/
lemma isGP_coords (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) :
    IsGaussianProcess (fun (j : Fin d × ℝ≥0) ω => B j.2 ω j.1) P := by
  classical
  refine ⟨fun I => ?_⟩
  set τ : Finset ℝ≥0 := I.image Prod.snd with hτ
  set V : Fin d → Ω → (τ → ℝ) := fun i ω => τ.restrict (fun t => B t ω i) with hV
  have hVi : ∀ i, HasGaussianLaw (V i) P := fun i =>
    ((hB.2.2.1 i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw τ
  have hrm : Measurable (fun p : ℝ≥0 → ℝ => τ.restrict p) :=
    measurable_pi_lambda _ (fun j => measurable_pi_apply _)
  have hind : iIndepFun V P := hB.2.2.2.comp (fun _ p => τ.restrict p) (fun _ => hrm)
  have hjoint := iIndepFun.hasGaussianLaw hVi hind
  have hmem : ∀ j : I, j.1.2 ∈ τ := fun j => Finset.mem_image_of_mem _ j.2
  let L : (Fin d → τ → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi (fun j : I =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ => ℝ) ⟨j.1.2, hmem j⟩).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => τ → ℝ) j.1.1))
  have h := hjoint.map_fun L
  have e : (fun ω => I.restrict ((fun (j : Fin d × ℝ≥0) ω => B j.2 ω j.1) · ω)) =
      fun ω => L (fun i => V i ω) := by
    funext ω; funext j; rfl
  rw [e]; exact h

/-- Covariance of Brownian coordinates. -/
lemma cov_coords (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (i j : Fin d) (s t : ℝ≥0) :
    cov[fun ω => B s ω i, fun ω => B t ω j; P] = if i = j then ((min s t : ℝ≥0) : ℝ) else 0 := by
  split_ifs with hij
  · subst hij
    exact (hB.2.2.1 i).toIsPreBrownianReal.covariance_fun_eval s t
  · have hind := (hB.2.2.2.indepFun hij).comp (measurable_pi_apply s) (measurable_pi_apply t)
    exact hind.covariance_eq_zero
      (((hB.2.2.1 i).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_eval s).memLp_two
      (((hB.2.2.1 j).toIsPreBrownianReal.isGaussianProcess).hasGaussianLaw_eval t).memLp_two

/-- The Brownian bridge on `[0, T]` is independent of the endpoint `B_T`. -/
theorem bridge_indep (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) (hT : 0 < T) :
    IndepFun (fun ω (t : ℝ≥0) => B (min t T) ω - (((min t T : ℝ≥0) : ℝ) / T) • B T ω)
      (B T) P := by
  classical
  set Y₀ : Fin d × ℝ≥0 → Ω → ℝ := fun j ω => B j.2 ω j.1 with hY₀def
  set Xs : Fin d × ℝ≥0 → Ω → ℝ := fun j ω =>
    B (min j.2 T) ω j.1 - (((min j.2 T : ℝ≥0) : ℝ) / T) * B T ω j.1 with hXs
  set Ys : Fin d → Ω → ℝ := fun j ω => B T ω j with hYs
  have hY₀ : IsGaussianProcess Y₀ P := isGP_coords P B hB
  have hGP : IsGaussianProcess (Sum.elim Xs Ys) P := by
    refine isGP_lincomb P Y₀ hY₀ _ (fun k => ?_)
    rcases k with ⟨i, t⟩ | j
    · refine ⟨2, ![(i, min t T), (i, T)], ![1, -(((min t T : ℝ≥0) : ℝ) / T)], fun ω => ?_⟩
      simp [Fin.sum_univ_two, hXs, hY₀def, sub_eq_add_neg]
    · refine ⟨1, ![(j, T)], ![1], fun ω => ?_⟩
      simp [hYs, hY₀def]
  have hmem : ∀ j : Fin d × ℝ≥0, MemLp (Y₀ j) 2 P := fun j =>
    (hY₀.hasGaussianLaw_eval j).memLp_two
  have hmX : ∀ s, AEMeasurable (Xs s) P := fun s => (hGP.aemeasurable (Sum.inl s))
  have hmY : ∀ t, AEMeasurable (Ys t) P := fun t => (hGP.aemeasurable (Sum.inr t))
  have hcov : ∀ s t, cov[Xs s, Ys t; P] = 0 := by
    rintro ⟨i, t⟩ j
    have e : Xs (i, t) = fun ω => Y₀ (i, min t T) ω - (((min t T : ℝ≥0) : ℝ) / T) * Y₀ (i, T) ω :=
      rfl
    rw [e, covariance_fun_sub_left (hmem _) ((hmem _).const_mul _) (hmem (j, T)),
      covariance_const_mul_left]
    have c1 := cov_coords P B hB i j (min t T) T
    have c2 := cov_coords P B hB i j T T
    change cov[Y₀ (i, min t T), Y₀ (j, T); P] = _ at c1
    change cov[Y₀ (i, T), Y₀ (j, T); P] = _ at c2
    show cov[Y₀ (i, min t T), Y₀ (j, T); P] -
      (((min t T : ℝ≥0) : ℝ) / T) * cov[Y₀ (i, T), Y₀ (j, T); P] = 0
    rw [c1, c2]
    split_ifs
    · simp only [min_self, min_le_right, min_eq_left]
      have : (T : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · simp
  have hind := hGP.indepFun_of_covariance_eq_zero hmX hmY hcov
  -- push forward to paths and to `E d`
  set φ₁ : (Fin d × ℝ≥0 → ℝ) → (ℝ≥0 → E d) := fun f t => WithLp.toLp 2 (fun i => f (i, t))
    with hφ₁
  set φ₂ : (Fin d → ℝ) → E d := fun f => WithLp.toLp 2 f with hφ₂
  have hφ₁m : Measurable φ₁ := by
    refine measurable_pi_lambda _ (fun t => ?_)
    exact (PiLp.volume_preserving_toLp (Fin d)).measurable.comp
      (measurable_pi_lambda _ (fun i => measurable_pi_apply _))
  have hφ₂m : Measurable φ₂ := (PiLp.volume_preserving_toLp (Fin d)).measurable
  have h2 := hind.comp hφ₁m hφ₂m
  convert h2 using 1
  · funext ω t
    simp only [Function.comp_apply, hφ₁, hXs]
    ext i
    simp
  · funext ω
    simp only [Function.comp_apply, hφ₂, hYs]

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The path `t ↦ w t + (t ∧ T)/T · z`. -/
noncomputable def pz (T : ℝ≥0) (w : Path d) (z : E d) : Path d :=
  fun t => w t + (((min t T : ℝ≥0) : ℝ) / T) • z

lemma pz_cont (T : ℝ≥0) (w : Path d) (hw : Continuous w) (z : E d) : Continuous (pz T w z) :=
  hw.add (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).smul
    continuous_const)

lemma pz_diff (T : ℝ≥0) (hT : 0 < T) (w : Path d) (z z' : E d) (t : ℝ≥0) :
    ‖pz T w z t - pz T w z' t‖ ≤ ‖z - z'‖ := by
  have e : pz T w z t - pz T w z' t = (((min t T : ℝ≥0) : ℝ) / T) • (z - z') := by
    simp only [pz, smul_sub]; abel
  rw [e, norm_smul]
  have hT' : (0:ℝ) < T := hT
  have h1 : ‖(((min t T : ℝ≥0) : ℝ) / T)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one hT']
    exact_mod_cast min_le_right t T
  calc _ ≤ 1 * ‖z - z'‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := one_mul _

lemma pz_T (T : ℝ≥0) (hT : 0 < T) (w : Path d) (z z' : E d) :
    pz T w z T - pz T w z' T = z - z' := by
  have hT' : (T : ℝ) ≠ 0 := by have : (0:ℝ) < T := hT; positivity
  simp only [pz, min_self, div_self hT', one_smul]; abel

/-- The solution map at time `T`, driven by `w + (·∧T)/T · z`, is a bi-Lipschitz bijection
in `z` for small `T`. -/
lemma psi_props (M : Model d) (T : ℝ≥0) (hT : 0 < T) (A : E d ≃L[ℝ] E d)
    (hA : ∀ v, A v = mat M.σ v)
    (hsmall : M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2)
    (w : Path d) (hw : Continuous w) (x : E d) :
    (∀ z z', ‖Phi M.g M.σ T (x, pz T w z) - Phi M.g M.σ T (x, pz T w z')‖ ≤
      (‖(A : E d →L[ℝ] E d)‖ + M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T)) * ‖z - z'‖) ∧
    (∀ z z', ‖z - z'‖ ≤ 2 * ‖(A.symm : E d →L[ℝ] E d)‖ *
      ‖Phi M.g M.σ T (x, pz T w z) - Phi M.g M.σ T (x, pz T w z')‖) ∧
    Function.Surjective (fun z => Phi M.g M.σ T (x, pz T w z)) := by
  have hL := IM4.Cop_nonneg M
  have hgl := g_lip M
  set ε := M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) with hε
  have hε0 : 0 ≤ ε := by positivity
  refine bilip A (fun z => Phi M.g M.σ T (x, pz T w z)) ε hε0 (by rw [mul_comm]; linarith) ?_
  intro z z'
  obtain ⟨z₁, hz₁, he₁, hP₁⟩ := Phi_spec M.g M.Cop hL hgl M.σ (pz T w z) (pz_cont T w hw z) x
  obtain ⟨z₂, hz₂, he₂, hP₂⟩ := Phi_spec M.g M.Cop hL hgl M.σ (pz T w z') (pz_cont T w hw z') x
  have hp := pert M.g M.Cop hL hgl M.σ (pz T w z) (pz T w z') x ‖z - z'‖ z₁ z₂ hz₁ hz₂ he₁ he₂
    (pz_diff T hT w z z') T
  rw [hP₁, hP₂, hA, ← pz_T T hT w z z']
  calc _ ≤ _ := hp
    _ = ε * ‖pz T w z T - pz T w z' T‖ := by rw [pz_T T hT w z z', hε]; ring

/-- The Brownian bridge path. -/
noncomputable def bridge (B : ℝ≥0 → Ω → E d) (T : ℝ≥0) (ω : Ω) : Path d :=
  fun t => B (min t T) ω - (((min t T : ℝ≥0) : ℝ) / T) • B T ω

lemma bridge_cont (B : ℝ≥0 → Ω → E d) (hBc : ∀ ω, Continuous (fun t => B t ω)) (T : ℝ≥0)
    (ω : Ω) : Continuous (bridge B T ω) :=
  ((hBc ω).comp (continuous_id.min continuous_const)).sub
    (((NNReal.continuous_coe.comp (continuous_id.min continuous_const)).div_const _).smul
      continuous_const)

lemma bridge_meas (B : ℝ≥0 → Ω → E d) (hBm : ∀ t, Measurable (B t)) (T : ℝ≥0) :
    Measurable (bridge B T) :=
  measurable_pi_lambda _ (fun t => (hBm _).sub ((hBm T).const_smul (((min t T : ℝ≥0) : ℝ) / T)))

lemma X_eq_Phi (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (T : ℝ≥0) (ω : Ω) :
    X x T ω = Phi M.g M.σ T (x, pz T (bridge B T ω) (B T ω)) := by
  have hL := IM4.Cop_nonneg M
  have h1 := Phi_eq M.g M.Cop hL (g_lip M) M.σ x (pathOf B ω) (fun t => X x t ω)
    ((hX.2.2 x ω).1) ((hX.2.2 x ω).2) T
  rw [← h1]
  apply Phi_local
  intro t ht
  simp only [pathOf, pz, bridge, min_eq_left ht]
  abel

lemma meas_Psi (M : Model d) (T : ℝ≥0) (x : E d) :
    Measurable (fun q : Path d × E d => Phi M.g M.σ T (x, pz T q.1 q.2)) := by
  have hgc : Continuous M.g := (drift_lipschitz M).1.continuous
  refine (measurable_Phi M.g hgc M.σ T).comp (measurable_const.prodMk ?_)
  exact measurable_pi_lambda _ (fun t =>
    ((measurable_pi_apply t).comp measurable_fst).add (measurable_snd.const_smul (((min t T : ℝ≥0) : ℝ) / T)))

/-- Law identity via the independence of the bridge and the endpoint. -/
lemma law_eq (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (T : ℝ≥0) (hT : 0 < T) (S : Set (E d))
    (hS : MeasurableSet S) :
    P.map (X x T) S =
      ∫⁻ ω, (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} ∂P := by
  haveI : IsProbabilityMeasure P := hX.1
  have hB := hX.2.1
  have hWm := bridge_meas B hB.1 T
  have hZm : Measurable (B T) := hB.1 T
  have hind : IndepFun (bridge B T) (B T) P := by
    have := bridge_indep P B hB T hT
    exact this
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hWm.aemeasurable hZm.aemeasurable).1 hind
  set Ψ := fun q : Path d × E d => Phi M.g M.σ T (x, pz T q.1 q.2) with hΨ
  have hΨm : Measurable Ψ := meas_Psi M T x
  have e1 : X x T = Ψ ∘ (fun ω => (bridge B T ω, B T ω)) :=
    funext fun ω => X_eq_Phi M P B X hX x T ω
  have hXm : Measurable (X x T) := by rw [e1]; exact hΨm.comp (hWm.prodMk hZm)
  rw [Measure.map_apply hXm hS, e1, preimage_comp,
    ← Measure.map_apply (hWm.prodMk hZm) (hΨm hS), hprod,
    Measure.prod_apply (hΨm hS), lintegral_map (measurable_measure_prodMk_left (hΨm hS)) hWm]
  rfl

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.EE

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma X_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x : E d) (t : ℝ≥0) : Measurable (X x t) :=
  (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hX.2.1.1 X hX.2.2 x).2.1 t

lemma sg_meas (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (t : ℝ≥0) : Measurable (semigroup P X t φ) :=
  (markov_property M P B X hX φ hφ ⟨1, hb⟩ 0 0 t (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).1

/-- Semigroup property `P_{t+s} φ = P_t (P_s φ)`. -/
lemma sg_add (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∀ y, |φ y| ≤ 1)
    (x : E d) (t s : ℝ≥0) :
    semigroup P X (t + s) φ x = semigroup P X t (semigroup P X s φ) x := by
  have h := (markov_property M P B X hX φ hφ ⟨1, hb⟩ x t s (fun _ => 1) measurable_const
    ⟨1, fun _ => by simp⟩).2
  simp only [one_mul] at h
  exact h

lemma sg_bound (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (φ : E d → ℝ) (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) (x : E d) : |semigroup P X t φ x| ≤ 1 := by
  unfold semigroup
  have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => φ (X x t ω)) (C := 1)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb _)
  simpa [Real.norm_eq_abs] using this

lemma sg_smul (P : Measure Ω) (X : E d → ℝ≥0 → Ω → E d) (φ : E d → ℝ) (K : ℝ) (t : ℝ≥0)
    (x : E d) : semigroup P X t (fun y => K * φ y) x = K * semigroup P X t φ x := by
  unfold semigroup; rw [integral_const_mul]

/-- Invariance at the level of bounded functions: `∫ P_t φ dμ = ∫ φ dμ`. -/
lemma inv_integral (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (μ : Measure (E d))
    [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) (φ : E d → ℝ) (hφ : Measurable φ)
    (hb : ∀ y, |φ y| ≤ 1) (t : ℝ≥0) :
    ∫ y, semigroup P X t φ y ∂μ = ∫ y, φ y ∂μ := by
  have hP : IsProbabilityMeasure P := hX.1
  have hXm : ∀ y s, Measurable (X y s) := fun y s => X_meas M P B X hX y s
  have hj := IM4.joint_meas M B X hX.2.2 hXm t
  set ψ : E d → ℝ := fun y => φ y + 1 with hψ
  have hψ0 : ∀ y, 0 ≤ ψ y := fun y => by have := (abs_le.1 (hb y)).1; simp only [hψ]; linarith
  have hψm : Measurable ψ := hφ.add measurable_const
  have hψb : ∀ y, ψ y ≤ 2 := fun y => by have := (abs_le.1 (hb y)).2; simp only [hψ]; linarith
  have hinv := IM4.invariant_lintegral P X t hj μ hμ (fun y => ENNReal.ofReal (ψ y))
    (ENNReal.measurable_ofReal.comp hψm)
  have hint : ∀ y, Integrable (fun ω => ψ (X y t ω)) P := fun y =>
    Integrable.of_bound (hψm.comp (hXm y t)).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 _)]; exact hψb _)
  have hinner : ∀ y, ∫⁻ ω, ENNReal.ofReal (ψ (X y t ω)) ∂P =
      ENNReal.ofReal (semigroup P X t ψ y) := fun y =>
    (ofReal_integral_eq_lintegral_ofReal (hint y) (Eventually.of_forall fun ω => hψ0 _)).symm
  simp_rw [hinner] at hinv
  have hSψ : ∀ y, semigroup P X t ψ y = semigroup P X t φ y + 1 := by
    intro y; unfold semigroup
    have hφi : Integrable (fun ω => φ (X y t ω)) P := by
      have := (hint y).sub (integrable_const (1 : ℝ))
      refine this.congr (Eventually.of_forall fun ω => ?_)
      simp [hψ]
    simp only [hψ]; rw [integral_add hφi (integrable_const 1)]; simp
  have hSm := sg_meas M P B X hX φ hφ hb t
  have hSb := sg_bound P X φ hb t
  have hSψ0 : ∀ y, 0 ≤ semigroup P X t ψ y := fun y => by
    rw [hSψ]; have := (abs_le.1 (hSb y)).1; linarith
  have hiS : Integrable (fun y => semigroup P X t ψ y) μ :=
    Integrable.of_bound (by
      have : Measurable (fun y => semigroup P X t ψ y) := by
        simp_rw [hSψ]; exact hSm.add measurable_const
      exact this.aestronglyMeasurable) 2
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hSψ0 y), hSψ]
        have := (abs_le.1 (hSb y)).2; linarith)
  have hiψ : Integrable ψ μ := Integrable.of_bound hψm.aestronglyMeasurable 2
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (hψ0 y)]; exact hψb y)
  rw [← ofReal_integral_eq_lintegral_ofReal hiS (Eventually.of_forall hSψ0),
    ← ofReal_integral_eq_lintegral_ofReal hiψ (Eventually.of_forall hψ0)] at hinv
  have heq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hSψ0) (integral_nonneg hψ0)).1 hinv
  have hφμ : Integrable φ μ := Integrable.of_bound hφ.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have hSμ : Integrable (semigroup P X t φ) μ := Integrable.of_bound hSm.aestronglyMeasurable 1
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hSb y)
  simp_rw [hSψ] at heq
  simp only [hψ] at heq
  rw [integral_add hSμ (integrable_const 1), integral_add hφμ (integrable_const 1)] at heq
  linarith

end GPhNGIDiffusion.OccupationCLT.EE


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Uniform second moments on bounded sets of initial points. -/
lemma moment2 (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (r : ℝ) :
    ∃ m₂ : ℝ, 0 ≤ m₂ ∧ ∀ x : E d, ‖x‖ ≤ r → ∀ t : ℝ≥0,
      Integrable (fun ω => ‖X x t ω‖ ^ 2) P ∧ ∫ ω, ‖X x t ω‖ ^ 2 ∂P ≤ m₂ := by
  obtain ⟨V, hV, a, Aa, Bc, Cg, c₁, ha, hc₁, hbd, -, hmom⟩ := lemma_A_1_moments M P B X hX
  obtain ⟨k₁, hk₁, -, hEV, -⟩ := hmom 1 le_rfl
  refine ⟨(|Aa| * r ^ 2 + |Bc| + k₁ / c₁) / a, by positivity, fun x hx t => ?_⟩
  have hi := (hEV x t).1
  have hb := (hEV x t).2
  simp only [pow_one] at hi hb
  have hXm : Measurable (X x t) := EE.X_meas M P B X hX x t
  have hmeas : AEStronglyMeasurable (fun ω => ‖X x t ω‖ ^ 2) P :=
    ((continuous_norm.pow 2).measurable.comp hXm).aestronglyMeasurable
  have hle : ∀ ω, ‖X x t ω‖ ^ 2 ≤ V (X x t ω) / a := fun ω => by
    rw [le_div_iff₀ ha]; have := (hbd (X x t ω)).1; linarith
  have hint : Integrable (fun ω => ‖X x t ω‖ ^ 2) P :=
    (hi.div_const a).mono' hmeas (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨hint, ?_⟩
  have h1 : ∫ ω, ‖X x t ω‖ ^ 2 ∂P ≤ ∫ ω, V (X x t ω) / a ∂P :=
    integral_mono hint (hi.div_const a) hle
  rw [integral_div] at h1
  refine h1.trans ?_
  apply div_le_div_of_nonneg_right _ ha.le
  have hV0 : 0 ≤ V x := le_trans (by positivity) (hbd x).1
  have he1 : Real.exp (-c₁ * t) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0:ℝ) ≤ t := t.2; nlinarith)
  have he0 : 0 ≤ Real.exp (-c₁ * t) := (Real.exp_pos _).le
  have hVx : V x ≤ |Aa| * r ^ 2 + |Bc| := by
    have h2 := (hbd x).2
    have hx2 : ‖x‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    nlinarith [le_abs_self Aa, le_abs_self Bc, abs_nonneg Aa, sq_nonneg ‖x‖]
  have hk : 0 ≤ k₁ / c₁ := by positivity
  nlinarith [mul_le_of_le_one_left hV0 he1, mul_nonneg hk he0]

/-- Tails of a finite measure. -/
lemma tail_small (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    ∃ K : ℝ, 0 ≤ K ∧ μ {ω | K < f ω} ≤ 1 / 4 := by
  set s : ℕ → Set Ω := fun n => {ω | (n : ℝ) < f ω} with hs
  have hanti : Antitone s := fun m n hmn ω hω => by
    simp only [hs, mem_setOf_eq] at hω ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hmn) hω
  have hinter : (⋂ n, s n) = ∅ := by
    ext ω; simp only [hs, mem_iInter, mem_setOf_eq, mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨n, hn⟩ := exists_nat_ge (f ω)
    exact ⟨n, hn⟩
  have ht := tendsto_measure_iInter_atTop (μ := μ)
    (fun n => (measurableSet_lt measurable_const hf).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 (1 / 4) (by norm_num)).exists
  exact ⟨n, by positivity, hn.le⟩


/-- Deterministic slice bound: a bi-Lipschitz surjection pulls the normalized Lebesgue
measure on the unit ball back into a bounded region where the law has a density bound. -/
lemma slice_lower (μ : Measure (E d)) (ψ : E d → E d) (Λ κ R₀ c : ℝ) (hΛ : 0 < Λ) (hκ0 : 0 ≤ κ) (hc : 0 < c)
    (hlip : ∀ z z', ‖ψ z - ψ z'‖ ≤ Λ * ‖z - z'‖)
    (hinv : ∀ z z', ‖z - z'‖ ≤ 2 * κ * ‖ψ z - ψ z'‖) (hsurj : Function.Surjective ψ)
    (h0 : ‖ψ 0‖ ≤ R₀)
    (hlaw : ∀ S : Set (E d), MeasurableSet S → S ⊆ Metric.closedBall 0 (2 * κ * (R₀ + 1)) →
      ENNReal.ofReal c * volume S ≤ μ S)
    (S : Set (E d)) (hS : MeasurableSet S) :
    ENNReal.ofReal (c / Λ ^ d) * volume (S ∩ Metric.closedBall 0 1) ≤ μ (ψ ⁻¹' S) := by
  have hlipW : LipschitzWith Λ.toNNReal ψ := LipschitzWith.of_dist_le_mul fun z z' => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hΛ.le]; exact hlip z z'
  have hSm : MeasurableSet (S ∩ Metric.closedBall (0 : E d) 1) := hS.inter measurableSet_closedBall
  have hSωm : MeasurableSet (ψ ⁻¹' (S ∩ Metric.closedBall 0 1)) := hlipW.continuous.measurable hSm
  have hSωR : ψ ⁻¹' (S ∩ Metric.closedBall 0 1) ⊆ Metric.closedBall 0 (2 * κ * (R₀ + 1)) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hinv z 0
    rw [sub_zero] at h1
    have hz1 : ‖ψ z‖ ≤ 1 := by
      have := hz.2; rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc ‖z‖ ≤ 2 * κ * ‖ψ z - ψ 0‖ := h1
      _ ≤ 2 * κ * (‖ψ z‖ + ‖ψ 0‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * κ * (R₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have himg : ψ '' (ψ ⁻¹' (S ∩ Metric.closedBall 0 1)) = S ∩ Metric.closedBall 0 1 :=
    image_preimage_eq _ hsurj
  have hvol := vol_image_le ψ Λ.toNNReal hlipW (ψ ⁻¹' (S ∩ Metric.closedBall 0 1))
  rw [himg] at hvol
  have hK : ((Λ.toNNReal : ℝ≥0) : ℝ≥0∞) ^ d = ENNReal.ofReal (Λ ^ d) := by
    rw [ENNReal.ofReal_pow hΛ.le]; rfl
  rw [hK] at hvol
  have hΛd : 0 < Λ ^ d := pow_pos hΛ d
  calc ENNReal.ofReal (c / Λ ^ d) * volume (S ∩ Metric.closedBall 0 1)
      ≤ ENNReal.ofReal (c / Λ ^ d) *
          (ENNReal.ofReal (Λ ^ d) * volume (ψ ⁻¹' (S ∩ Metric.closedBall 0 1))) := by gcongr
    _ = ENNReal.ofReal c * volume (ψ ⁻¹' (S ∩ Metric.closedBall 0 1)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ c hΛd.ne']
    _ ≤ μ (ψ ⁻¹' (S ∩ Metric.closedBall 0 1)) := hlaw _ hSωm hSωR
    _ ≤ μ (ψ ⁻¹' S) := measure_mono (fun z hz => hz.1)


/-- With probability at least `1/2`, the bridge-driven solution started from `z = 0` stays in a
fixed ball, uniformly over bounded initial points. -/
lemma good_event (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (T : ℝ≥0) (hT : 0 < T)
    (A : E d ≃L[ℝ] E d) (hA : ∀ v, A v = mat M.σ v)
    (hsmall : M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2) (r : ℝ) :
    ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ x : E d, ‖x‖ ≤ r →
      (1 / 2 : ℝ≥0∞) ≤ P {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ R₀} := by
  haveI hP : IsProbabilityMeasure P := hX.1
  have hB := hX.2.1
  have hL := IM4.Cop_nonneg M
  obtain ⟨m₂, hm₂0, hm₂⟩ := moment2 M P B X hX r
  obtain ⟨K₀, hK₀, hK₀P⟩ :=
    tail_small P (fun ω => ‖B T ω‖) (continuous_norm.measurable.comp (hB.1 T))
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = ‖(A : E d →L[ℝ] E d)‖ +
      M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := by rw [hΛdef]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * m₂ + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨Real.sqrt D + Λ * K₀, by positivity, fun x hx => ?_⟩
  have hΨ0m : Measurable (fun ω => Phi M.g M.σ T (x, pz T (bridge B T ω) 0)) := by
    have h1 : Measurable (fun ω => (bridge B T ω, (0 : E d))) :=
      (bridge_meas B hB.1 T).prodMk (measurable_const (a := (0 : E d)))
    exact Measurable.comp (g := fun q : Path d × E d => Phi M.g M.σ T (x, pz T q.1 q.2))
      (f := fun ω => (bridge B T ω, (0 : E d))) (meas_Psi M T x) h1
  have hGm : MeasurableSet {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤
      Real.sqrt D + Λ * K₀} :=
    measurableSet_le (continuous_norm.measurable.comp hΨ0m) measurable_const
  have hXt : P {ω | D ≤ ‖X x T ω‖ ^ 2} ≤ 1 / 4 := by
    have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (Eventually.of_forall fun ω => sq_nonneg ‖X x T ω‖) (hm₂ x hx T).1 D
    have h1 : P.real {ω | D ≤ ‖X x T ω‖ ^ 2} ≤ 1 / 4 := by
      have h2 := hcheb.trans (hm₂ x hx T).2
      have h3 : D * P.real {ω | D ≤ ‖X x T ω‖ ^ 2} ≤ D * (1 / 4) := by
        refine h2.trans ?_; rw [hD]; linarith
      exact le_of_mul_le_mul_left h3 hD0
    rw [← ofReal_measureReal]
    calc ENNReal.ofReal (P.real _) ≤ ENNReal.ofReal (1 / 4) := ENNReal.ofReal_le_ofReal h1
      _ = 1 / 4 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hsub : {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ Real.sqrt D + Λ * K₀}ᶜ ⊆
      {ω | D ≤ ‖X x T ω‖ ^ 2} ∪ {ω | K₀ < ‖B T ω‖} := by
    intro ω hω
    by_contra hc2
    simp only [mem_union, mem_setOf_eq, not_or, not_le, not_lt] at hc2
    apply hω
    simp only [mem_setOf_eq]
    have hpr := psi_props M T hT A hA hsmall (bridge B T ω) (bridge_cont B hB.2.1 T ω) x
    have h1 := hpr.1 0 (B T ω)
    rw [← X_eq_Phi M P B X hX x T ω, zero_sub, norm_neg, ← hΛdef] at h1
    have h2 : ‖X x T ω‖ < Real.sqrt D := by
      rw [← Real.sqrt_sq (norm_nonneg (X x T ω))]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hc2.1
    have h3 : Λ * ‖B T ω‖ ≤ Λ * K₀ := mul_le_mul_of_nonneg_left hc2.2 hΛ0
    have h4 := norm_le_norm_sub_add (Phi M.g M.σ T (x, pz T (bridge B T ω) 0)) (X x T ω)
    linarith
  have hc_le : P {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤
      Real.sqrt D + Λ * K₀}ᶜ ≤ 1 / 2 := by
    calc _ ≤ P ({ω | D ≤ ‖X x T ω‖ ^ 2} ∪ {ω | K₀ < ‖B T ω‖}) := measure_mono hsub
      _ ≤ P {ω | D ≤ ‖X x T ω‖ ^ 2} + P {ω | K₀ < ‖B T ω‖} := measure_union_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hXt hK₀P
      _ = 1 / 2 := by
        rw [ENNReal.div_add_div_same, one_add_one_eq_two, ENNReal.div_eq_div_iff] <;> norm_num
  have hsum := measure_add_measure_compl (μ := P) hGm
  rw [measure_univ] at hsum
  by_contra hlt
  push_neg at hlt
  have : (1 : ℝ≥0∞) < 1 / 2 + 1 / 2 :=
    calc (1 : ℝ≥0∞) = _ := hsum.symm
      _ < 1 / 2 + 1 / 2 := ENNReal.add_lt_add_of_lt_of_le (by norm_num) hlt hc_le
  rw [ENNReal.add_halves] at this
  exact lt_irrefl _ this


/-- Minorization for small times. -/
theorem minor_small (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (T : ℝ≥0) (hT : 0 < T)
    (A : E d ≃L[ℝ] E d) (hA : ∀ v, A v = mat M.σ v)
    (hsmall : M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2) (r : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧
      ∀ x : E d, ‖x‖ ≤ r → ENNReal.ofReal α • ν ≤ P.map (X x T) := by
  haveI hP : IsProbabilityMeasure P := hX.1
  have hB := hX.2.1
  have hL := IM4.Cop_nonneg M
  obtain ⟨R₀, hR₀0, hG⟩ := good_event M P B X hX T hT A hA hsmall r
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖(A.symm : E d →L[ℝ] E d)‖ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = ‖(A : E d →L[ℝ] E d)‖ +
      M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) + 1 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛdef]; positivity
  obtain ⟨c, hc, hlaw⟩ := law_lower P B hB T hT (2 * κ * (R₀ + 1))
  obtain ⟨c', hc'⟩ : ∃ c', c' = c / Λ ^ d := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have hB₁m : MeasurableSet (Metric.closedBall (0 : E d) 1) := measurableSet_closedBall
  have hvolpos : 0 < volume (Metric.closedBall (0 : E d) 1) :=
    Metric.measure_closedBall_pos volume 0 one_pos
  have hvolfin : volume (Metric.closedBall (0 : E d) 1) ≠ ∞ := measure_closedBall_lt_top.ne
  obtain ⟨V₁, hV₁⟩ : ∃ V₁, V₁ = (volume (Metric.closedBall (0 : E d) 1)).toReal := ⟨_, rfl⟩
  have hV₁0 : 0 < V₁ := by rw [hV₁]; exact ENNReal.toReal_pos hvolpos.ne' hvolfin
  have hvB : volume (Metric.closedBall (0 : E d) 1) = ENNReal.ofReal V₁ := by
    rw [hV₁, ENNReal.ofReal_toReal hvolfin]
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min (1 / 2) (c' / 2 * V₁) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact lt_min (by norm_num) (by positivity)
  have hα1 : α < 1 := by rw [hα]; exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨α, hα0, hα1,
    (volume (Metric.closedBall (0 : E d) 1))⁻¹ • volume.restrict (Metric.closedBall 0 1), ?_,
    fun x hx => ?_⟩
  · constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hvolpos.ne' hvolfin]
  -- lower bound for every measurable set
  have hlow : ∀ S : Set (E d), MeasurableSet S →
      1 / 2 * (ENNReal.ofReal c' * volume (S ∩ Metric.closedBall 0 1)) ≤ P.map (X x T) S := by
    intro S hS
    rw [law_eq M P B X hX x T hT S hS]
    have hGm : MeasurableSet {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ R₀} := by
      have h1 : Measurable (fun ω => (bridge B T ω, (0 : E d))) :=
        (bridge_meas B hB.1 T).prodMk (measurable_const (a := (0 : E d)))
      have h2 := Measurable.comp (g := fun q : Path d × E d => Phi M.g M.σ T (x, pz T q.1 q.2))
        (f := fun ω => (bridge B T ω, (0 : E d))) (meas_Psi M T x) h1
      exact measurableSet_le (continuous_norm.measurable.comp h2) measurable_const
    have hω : ∀ ω ∈ {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ R₀},
        ENNReal.ofReal c' * volume (S ∩ Metric.closedBall 0 1) ≤
        (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} := by
      intro ω hωG
      have hpr := psi_props M T hT A hA hsmall (bridge B T ω) (bridge_cont B hB.2.1 T ω) x
      rw [← hκ] at hpr
      have hlip : ∀ z z', ‖Phi M.g M.σ T (x, pz T (bridge B T ω) z) -
          Phi M.g M.σ T (x, pz T (bridge B T ω) z')‖ ≤ Λ * ‖z - z'‖ := fun z z' =>
        (hpr.1 z z').trans (mul_le_mul_of_nonneg_right (by rw [hΛdef]; linarith) (norm_nonneg _))
      have := slice_lower (P.map (B T)) (fun z => Phi M.g M.σ T (x, pz T (bridge B T ω) z))
        Λ κ R₀ c hΛ0 hκ0 hc hlip hpr.2.1 hpr.2.2 hωG hlaw S hS
      rw [← hc'] at this
      exact this
    calc 1 / 2 * (ENNReal.ofReal c' * volume (S ∩ Metric.closedBall 0 1))
        ≤ P {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ R₀} *
            (ENNReal.ofReal c' * volume (S ∩ Metric.closedBall 0 1)) := by
          gcongr; exact hG x hx
      _ = ∫⁻ ω in {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ R₀},
            ENNReal.ofReal c' * volume (S ∩ Metric.closedBall 0 1) ∂P := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ ω in {ω | ‖Phi M.g M.σ T (x, pz T (bridge B T ω) 0)‖ ≤ R₀},
            (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} ∂P :=
          setLIntegral_mono' hGm hω
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- compare with `α ν`
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul,
    smul_eq_mul]
  refine le_trans ?_ (hlow S hS)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [hvB, ← ENNReal.ofReal_inv_of_pos hV₁0, ← ENNReal.ofReal_mul hα0.le]
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h12, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_iff₀ hV₁0]
  calc α ≤ c' / 2 * V₁ := by rw [hα]; exact min_le_right _ _
    _ = 1 / 2 * c' * V₁ := by ring


/-- The semigroup applied to an indicator is a transition probability. -/
lemma sg_ind (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (S : Set (E d)) (hS : MeasurableSet S) (t : ℝ≥0) (y : E d) :
    semigroup P X t (S.indicator 1) y = (P.map (X y t)).real S := by
  unfold semigroup
  have hm := EE.X_meas M P B X hX y t
  have h := integral_map (μ := P) hm.aemeasurable (f := S.indicator (1 : E d → ℝ))
    ((measurable_const.indicator hS).aestronglyMeasurable)
  rw [integral_indicator_one hS] at h
  exact h.symm

lemma ind_bound (S : Set (E d)) (y : E d) : |S.indicator (1 : E d → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ S
  · rw [indicator_of_mem h]; simp
  · rw [indicator_of_notMem h]; simp

/-- Chebyshev: bounded initial points stay in a fixed ball with probability `≥ 1/2`. -/
lemma stay_ball (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (r : ℝ) :
    ∃ R' : ℝ, ∀ x : E d, ‖x‖ ≤ r → ∀ t : ℝ≥0, 1 / 2 ≤ P.real {ω | ‖X x t ω‖ ≤ R'} := by
  haveI hP : IsProbabilityMeasure P := hX.1
  obtain ⟨m₂, hm₂0, hm₂⟩ := moment2 M P B X hX r
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 4 * m₂ + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  refine ⟨Real.sqrt D, fun x hx t => ?_⟩
  have hXm := EE.X_meas M P B X hX x t
  have hcheb := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (Eventually.of_forall fun ω => sq_nonneg ‖X x t ω‖) (hm₂ x hx t).1 D
  have h1 : P.real {ω | D ≤ ‖X x t ω‖ ^ 2} ≤ 1 / 4 := by
    have h2 := hcheb.trans (hm₂ x hx t).2
    have h3 : D * P.real {ω | D ≤ ‖X x t ω‖ ^ 2} ≤ D * (1 / 4) := by
      refine h2.trans ?_; rw [hD]; linarith
    exact le_of_mul_le_mul_left h3 hD0
  have hGm : MeasurableSet {ω | ‖X x t ω‖ ≤ Real.sqrt D} :=
    measurableSet_le (continuous_norm.measurable.comp hXm) measurable_const
  have hsub : {ω | ‖X x t ω‖ ≤ Real.sqrt D}ᶜ ⊆ {ω | D ≤ ‖X x t ω‖ ^ 2} := by
    intro ω hω
    simp only [mem_compl_iff, mem_setOf_eq, not_le] at hω ⊢
    have := (Real.sqrt_lt' (lt_of_le_of_lt (Real.sqrt_nonneg _) hω)).1 hω
    linarith
  have h4 : P.real {ω | ‖X x t ω‖ ≤ Real.sqrt D}ᶜ ≤ 1 / 4 :=
    (measureReal_mono hsub).trans h1
  have h5 := measureReal_add_measureReal_compl (μ := P) hGm
  rw [probReal_univ] at h5
  linarith

/-- Minorization on bounded sets at every positive time. -/
theorem minorization_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (T : ℝ≥0) (hT : 0 < T) (r : ℝ) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧
      ∀ x : E d, ‖x‖ ≤ r → ENNReal.ofReal α • ν ≤ P.map (X x T) := by
  haveI hP : IsProbabilityMeasure P := hX.1
  have hL := IM4.Cop_nonneg M
  obtain ⟨A, hA⟩ := sigma_equiv M
  -- a small time `T₀ ≤ T`
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (M.Cop + 1) * (‖mat M.σ‖ + 1) *
      (‖(A.symm : E d →L[ℝ] E d)‖ + 1) * Real.exp M.Cop := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ≥0, T₀ = min T (min 1 (1 / Q).toNNReal) := ⟨_, rfl⟩
  have hT₀0 : 0 < T₀ := by
    rw [hT₀]; refine lt_min hT (lt_min one_pos ?_)
    exact Real.toNNReal_pos.2 (by positivity)
  have hT₀T : T₀ ≤ T := by rw [hT₀]; exact min_le_left _ _
  have hT₀1 : (T₀ : ℝ) ≤ 1 := by
    have : T₀ ≤ 1 := by rw [hT₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have hT₀Q : (T₀ : ℝ) ≤ 1 / Q := by
    have : T₀ ≤ (1 / Q).toNNReal := by rw [hT₀]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ((T₀ : ℝ≥0) : ℝ) ≤ (((1 / Q).toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast this
    rwa [Real.coe_toNNReal _ (by positivity)] at h2
  have hsmall : M.Cop * T₀ * ‖mat M.σ‖ * Real.exp (M.Cop * T₀) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2 := by
    have hT0' : (0:ℝ) ≤ T₀ := T₀.2
    have he : Real.exp (M.Cop * T₀) ≤ Real.exp M.Cop :=
      Real.exp_le_exp.2 (by nlinarith)
    have hσ := norm_nonneg (mat M.σ)
    have hκ := norm_nonneg ((A.symm : E d →L[ℝ] E d))
    have hTQ : (T₀ : ℝ) * Q ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hT₀Q hQ0.le
      rwa [one_div, inv_mul_cancel₀ hQ0.ne'] at this
    calc M.Cop * T₀ * ‖mat M.σ‖ * Real.exp (M.Cop * T₀) * ‖(A.symm : E d →L[ℝ] E d)‖
        ≤ (M.Cop + 1) * T₀ * (‖mat M.σ‖ + 1) * Real.exp M.Cop *
            (‖(A.symm : E d →L[ℝ] E d)‖ + 1) := by gcongr <;> linarith
      _ = (T₀ * Q) / 2 := by rw [hQ]; ring
      _ ≤ 1 / 2 := by linarith
  obtain ⟨R', hR'⟩ := stay_ball M P B X hX r
  obtain ⟨α, hα0, hα1, ν, hν, hmin⟩ := minor_small M P B X hX T₀ hT₀0 A hA hsmall R'
  refine ⟨α / 2, by positivity, by linarith, ν, hν, fun x hx => ?_⟩
  rw [Measure.le_iff]
  intro S hS
  rw [Measure.smul_apply, smul_eq_mul]
  haveI : IsProbabilityMeasure (P.map (X x T)) :=
    Measure.isProbabilityMeasure_map (EE.X_meas M P B X hX x T).aemeasurable
  -- real-valued inequality
  have hreal : α / 2 * ν.real S ≤ (P.map (X x T)).real S := by
    have hφm : Measurable (S.indicator (1 : E d → ℝ)) := measurable_const.indicator hS
    have hmk := markov_property M P B X hX (S.indicator 1) hφm ⟨1, ind_bound S⟩ x (T - T₀) T₀
      (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    simp only [one_mul] at hmk
    rw [tsub_add_cancel_of_le hT₀T] at hmk
    obtain ⟨hsgm, hmk⟩ := hmk
    have hXs := EE.X_meas M P B X hX x (T - T₀)
    have e1 : (P.map (X x T)).real S = ∫ ω, S.indicator 1 (X x T ω) ∂P := by
      rw [← sg_ind M P B X hX S hS T x]; rfl
    rw [e1, hmk]
    set G := {ω | ‖X x (T - T₀) ω‖ ≤ R'} with hG
    have hGm : MeasurableSet G :=
      measurableSet_le (continuous_norm.measurable.comp hXs) measurable_const
    have hpt : ∀ ω, G.indicator (fun _ => α * ν.real S) ω ≤
        semigroup P X T₀ (S.indicator 1) (X x (T - T₀) ω) := by
      intro ω
      rw [sg_ind M P B X hX S hS T₀]
      haveI : IsProbabilityMeasure (P.map (X (X x (T - T₀) ω) T₀)) :=
        Measure.isProbabilityMeasure_map (EE.X_meas M P B X hX _ T₀).aemeasurable
      by_cases hω : ω ∈ G
      · rw [indicator_of_mem hω]
        have h1 := (Measure.le_iff.1 (hmin _ hω)) S hS
        rw [Measure.smul_apply, smul_eq_mul] at h1
        have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα0.le] at h2
        exact h2
      · rw [indicator_of_notMem hω]; exact measureReal_nonneg
    have hint1 : Integrable (G.indicator (fun _ => α * ν.real S)) P :=
      (integrable_const _).indicator hGm
    have hint2 : Integrable (fun ω => semigroup P X T₀ (S.indicator 1) (X x (T - T₀) ω)) P :=
      Integrable.of_bound (hsgm.comp hXs).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact EE.sg_bound P X _ (ind_bound S) T₀ _)
    have h3 := integral_mono hint1 hint2 hpt
    rw [integral_indicator_const _ hGm, smul_eq_mul] at h3
    have h4 := hR' x hx (T - T₀)
    have hν0 : 0 ≤ ν.real S := measureReal_nonneg
    refine le_trans ?_ h3
    rw [← hG] at h4
    nlinarith [mul_nonneg hα0.le hν0]
  have h1 : ENNReal.ofReal (α / 2) * ν S = ENNReal.ofReal (α / 2 * ν.real S) := by
    rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
  rw [h1, ← ofReal_measureReal (μ := P.map (X x T)) (s := S)]
  exact ENNReal.ofReal_le_ofReal hreal

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma gauss_pdf_le_zero (T : ℝ≥0) (x : ℝ) : gaussianPDFReal 0 T x ≤ gaussianPDFReal 0 T 0 := by
  have h := gauss_pdf_ge T |x| 0 (by simp)
  have e : gaussianPDFReal 0 T |x| = gaussianPDFReal 0 T x := by
    unfold gaussianPDFReal; simp [sq_abs]
  rwa [e] at h

/-- Lebesgue upper bound for the law of `B_T`. -/
lemma law_upper (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (T : ℝ≥0) (hT : 0 < T) (S : Set (E d))
    (hS : MeasurableSet S) :
    P.map (B T) S ≤ ENNReal.ofReal (gaussianPDFReal 0 T 0 ^ d) * volume S := by
  set g : ℝ → ℝ := gaussianPDFReal 0 T with hg
  have hBm : Measurable (B T) := hB.1 T
  have hpi := law_coords P B hB T
  have hgauss : gaussianReal 0 T = (volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (g x)) := gaussianReal_of_var_ne_zero 0 hT.ne'
  have hpw := pi_withDensity_eq (ι := Fin d) (fun _ => g) (fun _ => measurable_gaussianPDFReal 0 T)
    (fun _ x => gaussianPDFReal_nonneg 0 T x) (fun _ => integrable_gaussianPDFReal 0 T)
  rw [← hgauss] at hpw
  set S' : Set (Fin d → ℝ) := (fun x => WithLp.toLp 2 x) ⁻¹' S with hS'
  have hS'm : MeasurableSet S' := (PiLp.volume_preserving_toLp (Fin d)).measurable hS
  have e1 : P.map (B T) S = P.map (fun ω => (B T ω).ofLp) S' := by
    rw [Measure.map_apply hBm hS, Measure.map_apply (by fun_prop) hS'm]
    rfl
  have e2 : volume S = volume S' :=
    ((PiLp.volume_preserving_toLp (Fin d)).measure_preimage hS.nullMeasurableSet).symm
  rw [e1, e2, hpi, hpw, withDensity_apply _ hS'm, ← setLIntegral_const]
  refine setLIntegral_mono' hS'm (fun x _ => ?_)
  apply ENNReal.ofReal_le_ofReal
  have hpc : g 0 ^ d = ∏ _i : Fin d, g 0 := by simp [Finset.prod_const]
  rw [hpc]
  exact Finset.prod_le_prod (fun i _ => gaussianPDFReal_nonneg 0 T _)
    (fun i _ => gauss_pdf_le_zero T _)

/-- Preimage volume bound for a surjective map with Lipschitz inverse. -/
lemma vol_preimage_le (ψ : E d → E d) (κ : ℝ) (hκ : 0 ≤ κ)
    (hinv : ∀ z z', ‖z - z'‖ ≤ κ * ‖ψ z - ψ z'‖) (hsurj : Function.Surjective ψ)
    (A : Set (E d)) : volume (ψ ⁻¹' A) ≤ ENNReal.ofReal (κ ^ d) * volume A := by
  set φ := Function.surjInv hsurj with hφ
  have hφr : ∀ a, ψ (φ a) = a := Function.surjInv_eq hsurj
  have hlip : LipschitzWith κ.toNNReal φ := LipschitzWith.of_dist_le_mul fun a b => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hκ]
    have := hinv (φ a) (φ b)
    rwa [hφr, hφr] at this
  have himg : ψ ⁻¹' A = φ '' A := by
    ext z; constructor
    · intro hz
      refine ⟨ψ z, hz, ?_⟩
      have h1 := hinv (φ (ψ z)) z
      rw [hφr, sub_self, norm_zero, mul_zero] at h1
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
    · rintro ⟨a, ha, rfl⟩
      show ψ (φ a) ∈ A
      rw [hφr]; exact ha
  rw [himg]
  have h := vol_image_le φ κ.toNNReal hlip A
  have hK : ((κ.toNNReal : ℝ≥0) : ℝ≥0∞) ^ d = ENNReal.ofReal (κ ^ d) := by
    rw [ENNReal.ofReal_pow hκ]; rfl
  rwa [hK] at h

/-- Small-time density bound, uniform in the initial point. -/
lemma density_small (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (T : ℝ≥0) (hT : 0 < T)
    (A : E d ≃L[ℝ] E d) (hA : ∀ v, A v = mat M.σ v)
    (hsmall : M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E d, ∀ S : Set (E d), MeasurableSet S →
      P.map (X x T) S ≤ ENNReal.ofReal C * volume S := by
  haveI hP : IsProbabilityMeasure P := hX.1
  have hB := hX.2.1
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ‖(A.symm : E d →L[ℝ] E d)‖ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact norm_nonneg _
  have hg0 : 0 < gaussianPDFReal 0 T 0 := gaussianPDFReal_pos 0 T 0 hT.ne'
  refine ⟨gaussianPDFReal 0 T 0 ^ d * ((2 * κ) ^ d + 1), by positivity, fun x S hS => ?_⟩
  rw [law_eq M P B X hX x T hT S hS]
  have hω : ∀ ω, (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} ≤
      ENNReal.ofReal (gaussianPDFReal 0 T 0 ^ d * ((2 * κ) ^ d + 1)) * volume S := by
    intro ω
    have hpr := psi_props M T hT A hA hsmall (bridge B T ω) (bridge_cont B hB.2.1 T ω) x
    rw [← hκ] at hpr
    have hinv : ∀ z z', ‖z - z'‖ ≤ (2 * κ) * ‖Phi M.g M.σ T (x, pz T (bridge B T ω) z) -
        Phi M.g M.σ T (x, pz T (bridge B T ω) z')‖ := hpr.2.1
    have hv := vol_preimage_le (fun z => Phi M.g M.σ T (x, pz T (bridge B T ω) z)) (2 * κ)
      (by positivity) hinv hpr.2.2 S
    have hlip : LipschitzWith (‖(A : E d →L[ℝ] E d)‖ +
        M.Cop * T * ‖mat M.σ‖ * Real.exp (M.Cop * T)).toNNReal
        (fun z => Phi M.g M.σ T (x, pz T (bridge B T ω) z)) :=
      LipschitzWith.of_dist_le_mul fun z z' => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by
          have := IM4.Cop_nonneg M; positivity)]
        exact hpr.1 z z'
    have hmS : MeasurableSet {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} :=
      hlip.continuous.measurable hS
    calc (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S}
        ≤ ENNReal.ofReal (gaussianPDFReal 0 T 0 ^ d) *
            volume {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} :=
          law_upper P B hB T hT _ hmS
      _ ≤ ENNReal.ofReal (gaussianPDFReal 0 T 0 ^ d) *
            (ENNReal.ofReal ((2 * κ) ^ d) * volume S) := by gcongr; exact hv
      _ ≤ ENNReal.ofReal (gaussianPDFReal 0 T 0 ^ d) *
            (ENNReal.ofReal ((2 * κ) ^ d + 1) * volume S) := by
          gcongr; linarith
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  calc ∫⁻ ω, (P.map (B T)) {z | Phi M.g M.σ T (x, pz T (bridge B T ω) z) ∈ S} ∂P
      ≤ ∫⁻ _ω, ENNReal.ofReal (gaussianPDFReal 0 T 0 ^ d * ((2 * κ) ^ d + 1)) * volume S ∂P :=
        lintegral_mono hω
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]


/-- A positive time `T₀ ≤ T` small enough for the bi-Lipschitz argument. -/
lemma small_T (M : Model d) (A : E d ≃L[ℝ] E d) (T : ℝ≥0) (hT : 0 < T) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ T₀ ≤ T ∧ M.Cop * T₀ * ‖mat M.σ‖ * Real.exp (M.Cop * T₀) *
      ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2 := by
  have hL := IM4.Cop_nonneg M
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 2 * (M.Cop + 1) * (‖mat M.σ‖ + 1) *
      (‖(A.symm : E d →L[ℝ] E d)‖ + 1) * Real.exp M.Cop := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℝ≥0, T₀ = min T (min 1 (1 / Q).toNNReal) := ⟨_, rfl⟩
  have hT₀0 : 0 < T₀ := by
    rw [hT₀]; refine lt_min hT (lt_min one_pos ?_)
    exact Real.toNNReal_pos.2 (by positivity)
  have hT₀T : T₀ ≤ T := by rw [hT₀]; exact min_le_left _ _
  have hT₀1 : (T₀ : ℝ) ≤ 1 := by
    have : T₀ ≤ 1 := by rw [hT₀]; exact (min_le_right _ _).trans (min_le_left _ _)
    exact_mod_cast this
  have hT₀Q : (T₀ : ℝ) ≤ 1 / Q := by
    have : T₀ ≤ (1 / Q).toNNReal := by rw [hT₀]; exact (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ((T₀ : ℝ≥0) : ℝ) ≤ (((1 / Q).toNNReal : ℝ≥0) : ℝ) := by exact_mod_cast this
    rwa [Real.coe_toNNReal _ (by positivity)] at h2
  refine ⟨T₀, hT₀0, hT₀T, ?_⟩
  have hT0' : (0:ℝ) ≤ T₀ := T₀.2
  have he : Real.exp (M.Cop * T₀) ≤ Real.exp M.Cop :=
    Real.exp_le_exp.2 (by nlinarith)
  have hσ := norm_nonneg (mat M.σ)
  have hκ := norm_nonneg ((A.symm : E d →L[ℝ] E d))
  have hTQ : (T₀ : ℝ) * Q ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hT₀Q hQ0.le
    rwa [one_div, inv_mul_cancel₀ hQ0.ne'] at this
  calc M.Cop * T₀ * ‖mat M.σ‖ * Real.exp (M.Cop * T₀) * ‖(A.symm : E d →L[ℝ] E d)‖
      ≤ (M.Cop + 1) * T₀ * (‖mat M.σ‖ + 1) * Real.exp M.Cop *
          (‖(A.symm : E d →L[ℝ] E d)‖ + 1) := by gcongr <;> linarith
    _ = (T₀ * Q) / 2 := by rw [hQ]; ring
    _ ≤ 1 / 2 := by linarith

/-- For every positive time the law of `X^x_t` has a density bounded uniformly in `x`. -/
theorem density_bound_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) (T : ℝ≥0) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : E d, ∀ S : Set (E d), MeasurableSet S →
      P.map (X x T) S ≤ ENNReal.ofReal C * volume S := by
  haveI hP : IsProbabilityMeasure P := hX.1
  obtain ⟨A, hA⟩ := sigma_equiv M
  obtain ⟨T₀, hT₀0, hT₀T, hsmall⟩ := small_T M A T hT
  obtain ⟨C, hC, hden⟩ := density_small M P B X hX T₀ hT₀0 A hA hsmall
  refine ⟨C, hC, fun x S hS => ?_⟩
  rcases eq_or_ne (volume S) ∞ with hinf | hfin
  · rw [hinf, ENNReal.mul_top (by simpa using hC)]; exact le_top
  haveI : IsProbabilityMeasure (P.map (X x T)) :=
    Measure.isProbabilityMeasure_map (EE.X_meas M P B X hX x T).aemeasurable
  have hreal : (P.map (X x T)).real S ≤ C * (volume S).toReal := by
    have hφm : Measurable (S.indicator (1 : E d → ℝ)) := measurable_const.indicator hS
    have hmk := markov_property M P B X hX (S.indicator 1) hφm ⟨1, ind_bound S⟩ x (T - T₀) T₀
      (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
    simp only [one_mul] at hmk
    rw [tsub_add_cancel_of_le hT₀T] at hmk
    obtain ⟨hsgm, hmk⟩ := hmk
    have hXs := EE.X_meas M P B X hX x (T - T₀)
    have e1 : (P.map (X x T)).real S = ∫ ω, S.indicator 1 (X x T ω) ∂P := by
      rw [← sg_ind M P B X hX S hS T x]; rfl
    rw [e1, hmk]
    have hpt : ∀ ω, semigroup P X T₀ (S.indicator 1) (X x (T - T₀) ω) ≤
        C * (volume S).toReal := by
      intro ω
      rw [sg_ind M P B X hX S hS T₀]
      haveI : IsProbabilityMeasure (P.map (X (X x (T - T₀) ω) T₀)) :=
        Measure.isProbabilityMeasure_map (EE.X_meas M P B X hX _ T₀).aemeasurable
      have h1 := hden (X x (T - T₀) ω) S hS
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at h2
    have hint2 : Integrable (fun ω => semigroup P X T₀ (S.indicator 1) (X x (T - T₀) ω)) P :=
      Integrable.of_bound (hsgm.comp hXs).aestronglyMeasurable 1
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs]; exact EE.sg_bound P X _ (ind_bound S) T₀ _)
    calc ∫ ω, semigroup P X T₀ (S.indicator 1) (X x (T - T₀) ω) ∂P
        ≤ ∫ _ω, C * (volume S).toReal ∂P := integral_mono hint2 (integrable_const _) hpt
      _ = C * (volume S).toReal := by simp
  rw [← ofReal_measureReal (μ := P.map (X x T)) (s := S), ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_mul hC.le]
  exact ENNReal.ofReal_le_ofReal hreal

end GPhNGIDiffusion.OccupationCLT.MN

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X) (t : ℝ≥0) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : GPhNGIDiffusion.OccupationCLT.E d,
      ∀ S : Set (GPhNGIDiffusion.OccupationCLT.E d), MeasurableSet S →
      P.map (X x t) S ≤ ENNReal.ofReal C * volume S :=
  GPhNGIDiffusion.OccupationCLT.MN.density_bound_proof M P B X hX t ht
