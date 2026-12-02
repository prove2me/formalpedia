-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.markov_property
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:03:50.003094+00:00
-- url     : https://prove2.me/submissions/ac248b2e-7bdc-44aa-9324-4968b959d300

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Theorems.hex_3c.hex_ae.Thm_GPhNGIDiffusion_OccupationCLT_brownian_past_indep_future
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted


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
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma meas_coord' {B : ℝ≥0 → Ω → E d} (hB : ∀ t, Measurable (B t)) (t : ℝ≥0) (i : Fin d) :
    Measurable (fun ω => B t ω i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hB t)

/-- Reassemble coordinates into a Euclidean-valued finite path. -/
noncomputable def assemble (I : Finset ℝ≥0) (f : Fin d → I → ℝ) : I → E d :=
  fun r => WithLp.toLp 2 (fun i => f i r)

lemma measurable_assemble (I : Finset ℝ≥0) : Measurable (assemble (d := d) I) := by
  refine measurable_pi_lambda _ fun r => ?_
  have h1 : Measurable (fun f : Fin d → I → ℝ => fun i => f i r) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply r).comp (measurable_pi_apply i)
  exact (PiLp.continuous_toLp 2 _).measurable.comp h1

/-- Finite-dimensional laws of a family of independent coordinate processes. -/
lemma fd_law (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ≥0 → Ω → E d)
    (hY : ∀ t, Measurable (Y t)) (hind : iIndepFun (fun i ω t => Y t ω i) P)
    (hBr : ∀ i, IsPreBrownianReal (fun t ω => Y t ω i) P) (I : Finset ℝ≥0) :
    P.map (fun ω (r : I) => Y r ω) =
      (Measure.pi fun _ : Fin d => BrownianReal.projectiveFamily I).map (assemble I) := by
  have hcm : ∀ i, Measurable (fun ω (r : I) => Y r ω i) := fun i =>
    measurable_pi_lambda _ fun r => meas_coord' hY r i
  have hind' : iIndepFun (fun i ω (r : I) => Y r ω i) P := by
    have := hind.comp (fun _ (f : ℝ≥0 → ℝ) => I.restrict f)
      (fun _ => measurable_pi_lambda _ fun r => measurable_pi_apply _)
    exact this
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hcm i).aemeasurable)).1 hind'
  have hlaw : ∀ i, P.map (fun ω (r : I) => Y r ω i) = BrownianReal.projectiveFamily I :=
    fun i => ((hBr i).hasLaw I).map_eq
  simp_rw [hlaw] at hpi
  rw [← hpi, Measure.map_map (measurable_assemble I) (measurable_pi_lambda _ hcm)]
  rfl

lemma fd_law_eq (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (t : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω (r : I) => B (t + r) ω - B t ω) = P.map (fun ω (r : I) => B r ω) := by
  obtain ⟨hm, hc, hbr, hind⟩ := hB
  have h1 := fd_law P B hm hind (fun i => (hbr i).toIsPreBrownianReal) I
  have hm' : ∀ r, Measurable (fun ω => B (t + r) ω - B t ω) := fun r => (hm _).sub (hm _)
  have hind' : iIndepFun (fun i ω r => (B (t + r) ω - B t ω) i) P := by
    have := hind.comp (fun _ (f : ℝ≥0 → ℝ) => fun r => f (t + r) - f t)
      (fun _ => measurable_pi_lambda _ fun r => (measurable_pi_apply _).sub (measurable_pi_apply _))
    refine this.congr fun i => ?_
    exact Eventually.of_forall fun ω => by funext r; simp [PiLp.sub_apply]
  have hbr' : ∀ i, IsPreBrownianReal (fun r ω => (B (t + r) ω - B t ω) i) P := by
    intro i
    have := ((hbr i).shift t).toIsPreBrownianReal
    refine this.congr fun r => Eventually.of_forall fun ω => ?_
    simp [PiLp.sub_apply]
  have h2 := fd_law P (fun r ω => B (t + r) ω - B t ω) hm' hind' hbr' I
  rw [h1, h2]

lemma measurable_pathOf (B : ℝ≥0 → Ω → E d) (hm : ∀ t, Measurable (B t)) :
    Measurable (pathOf B) := measurable_pi_lambda _ hm

lemma measurable_shiftPath (B : ℝ≥0 → Ω → E d) (hm : ∀ t, Measurable (B t)) (t : ℝ≥0) :
    Measurable (shiftPath B t) :=
  measurable_pi_lambda _ fun r => (hm _).sub (hm _)

/-- The shifted increment path has the same law as the Brownian path. -/
lemma law_shift (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (t : ℝ≥0) :
    P.map (shiftPath B t) = P.map (pathOf B) := by
  have hm := hB.1
  set Q : ∀ I : Finset ℝ≥0, Measure (I → E d) := fun I => P.map (fun ω (r : I) => B r ω)
  haveI : ∀ I, IsFiniteMeasure (Q I) := fun I => by
    simp only [Q]; infer_instance
  have hres : ∀ I : Finset ℝ≥0, Measurable (I.restrict (π := fun _ : ℝ≥0 => E d)) :=
    fun I => measurable_pi_lambda _ fun r => measurable_pi_apply _
  have hA : IsProjectiveLimit (P.map (pathOf B)) Q := by
    intro I
    rw [Measure.map_map (hres I) (measurable_pathOf B hm)]
    rfl
  have hS : IsProjectiveLimit (P.map (shiftPath B t)) Q := by
    intro I
    rw [Measure.map_map (hres I) (measurable_shiftPath B hm t)]
    exact fd_law_eq P B hB t I
  exact hS.unique hA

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


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The shifted path is measurable with respect to the future-increment σ-algebra. -/
lemma shiftPath_comap_le (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) :
    MeasurableSpace.comap (shiftPath B t) inferInstance ≤
      MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => B (t + p.1) ω p.2 - B t ω p.2)
        inferInstance := by
  set F : Ω → (ℝ≥0 × Fin d → ℝ) := fun ω p => B (t + p.1) ω p.2 - B t ω p.2
  set κ : (ℝ≥0 × Fin d → ℝ) → Path d := fun f r => WithLp.toLp 2 (fun i => f (r, i))
  have hκ : Measurable κ := by
    refine measurable_pi_lambda _ fun r => ?_
    have h1 : Measurable (fun f : ℝ≥0 × Fin d → ℝ => fun i => f (r, i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    exact (PiLp.continuous_toLp 2 _).measurable.comp h1
  have heq : shiftPath B t = κ ∘ F := by
    funext ω r
    simp only [shiftPath, Function.comp, κ, F]
    ext i
    simp [PiLp.sub_apply]
  rw [heq, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono hκ.comap_le

lemma semigroup_measurable (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hsol : IsSolution M.g M.σ B X)
    (hXm : ∀ x s, Measurable (X x s)) (φ : E d → ℝ) (hφ : Measurable φ) (s : ℝ≥0) :
    Measurable (semigroup P X s φ) := by
  have hj := IM4.joint_meas M B X hsol hXm s
  have : StronglyMeasurable (fun p : E d × Ω => φ (X p.1 s p.2)) :=
    (hφ.comp hj).stronglyMeasurable
  exact (this.integral_prod_right' (ν := P)).measurable

theorem markov_proof (M : Model d) (P : Measure Ω) (B : ℝ≥0 → Ω → E d)
    (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (φ : E d → ℝ) (hφ : Measurable φ) (hb : ∃ K : ℝ, ∀ y, |φ y| ≤ K) (x : E d) (t s : ℝ≥0)
    (ξ : Ω → ℝ)
    (hξ : Measurable[⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance] ξ)
    (hξb : ∃ K : ℝ, ∀ ω, |ξ ω| ≤ K) :
    Measurable (semigroup P X s φ) ∧
      ∫ ω, ξ ω * φ (X x (t + s) ω) ∂P = ∫ ω, ξ ω * semigroup P X s φ (X x t ω) ∂P := by
  obtain ⟨hP, hB, hsol⟩ := hX
  obtain ⟨K, hK⟩ := hb
  obtain ⟨Kξ, hKξ⟩ := hξb
  have hBm := hB.1
  have hGle : AdaptedWork.past B t ≤ (inferInstance : MeasurableSpace Ω) :=
    iSup_le fun r => (hBm r.1).comap_le
  have hXt : Measurable[AdaptedWork.past B t] (X x t) :=
    (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hBm X hsol x).1 t
  have hXm : ∀ y r, Measurable (X y r) := fun y r =>
    (solution_adapted M.g M.Cop.toNNReal (drift_lipschitz M).1 M.σ B hBm X hsol y).2.1 r
  have hSm := semigroup_measurable M P B X hsol hXm φ hφ s
  refine ⟨hSm, ?_⟩
  -- the pair (Z, Y)
  set Z : Ω → E d × ℝ := fun ω => (X x t ω, ξ ω) with hZ
  set Y : Ω → Path d := shiftPath B t with hY
  have hZG : Measurable[AdaptedWork.past B t] Z := hXt.prodMk hξ
  have hZm : Measurable Z := hZG.mono hGle le_rfl
  have hYm : Measurable Y := measurable_shiftPath B hBm t
  have hind : IndepFun Z Y P := by
    rw [IndepFun_iff_Indep]
    have h0 := brownian_past_indep_future P B hB t
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h0 ?_) (shiftPath_comap_le B t)
    exact hZG.comap_le
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hZm.aemeasurable hYm.aemeasurable).1 hind
  -- the integrand on the product
  set F : (E d × ℝ) × Path d → ℝ := fun q => q.1.2 * φ (Phi M.g M.σ s (q.1.1, q.2)) with hF
  have hPhim := measurable_Phi M.g (AdaptedWork.lip_cont M.g M.Cop (g_lip M)) M.σ s
  have hFm : Measurable F :=
    (measurable_snd.comp measurable_fst).mul (hφ.comp (hPhim.comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  have hFb : ∀ q : (E d × ℝ) × Path d, |q.1.2| ≤ Kξ → ‖F q‖ ≤ Kξ * K := by
    intro q hq
    simp only [hF, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hq (hK _) (abs_nonneg _) (le_trans (abs_nonneg _) hq)
  -- LHS as an integral against the joint law
  have hL : ∫ ω, ξ ω * φ (X x (t + s) ω) ∂P = ∫ ω, F (Z ω, Y ω) ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hF, hZ, hY, Phi_shift M B X hsol x t s ω]
  have hZYm : Measurable (fun ω => (Z ω, Y ω)) := hZm.prodMk hYm
  rw [hL, ← integral_map hZYm.aemeasurable hFm.aestronglyMeasurable, hprod]
  have : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZm.aemeasurable
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hYm.aemeasurable
  have hFint : Integrable F ((P.map Z).prod (P.map Y)) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (Kξ * K) ?_
    have hae : ∀ᵐ z ∂(P.map Z), |z.2| ≤ Kξ := by
      rw [ae_map_iff hZm.aemeasurable (measurableSet_le (measurable_snd.abs) measurable_const)]
      exact Eventually.of_forall fun ω => hKξ ω
    have := (Measure.ae_ae_of_ae_prod (μ := P.map Z) (ν := P.map Y) (p := fun _ => True)
      (Eventually.of_forall fun _ => trivial))
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le (by fun_prop) measurable_const)]
    · filter_upwards [hae] with z hz
      exact Eventually.of_forall fun w => hFb (z, w) hz
  rw [integral_prod F hFint]
  -- inner integral
  have hinner : ∀ z : E d × ℝ, ∫ w, F (z, w) ∂(P.map Y) = z.2 * semigroup P X s φ z.1 := by
    intro z
    have hFz : Measurable fun w => F (z, w) := hFm.comp measurable_prodMk_left
    rw [hY, law_shift P B hB t, integral_map (measurable_pathOf B hBm).aemeasurable
      hFz.aestronglyMeasurable]
    simp only [hF, Phi_flow M B X hsol z.1 s, semigroup]
    rw [integral_const_mul]
  simp_rw [hinner]
  have hgm : Measurable fun z : E d × ℝ => z.2 * semigroup P X s φ z.1 :=
    measurable_snd.mul (hSm.comp measurable_fst)
  rw [integral_map hZm.aemeasurable hgm.aestronglyMeasurable]

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X)
    (φ : GPhNGIDiffusion.OccupationCLT.E d → ℝ) (hφ : Measurable φ)
    (hb : ∃ K : ℝ, ∀ y, |φ y| ≤ K) (x : GPhNGIDiffusion.OccupationCLT.E d) (t s : ℝ≥0) (ξ : Ω → ℝ)
    (hξ : Measurable[⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance] ξ)
    (hξb : ∃ K : ℝ, ∀ ω, |ξ ω| ≤ K) :
    Measurable (GPhNGIDiffusion.OccupationCLT.semigroup P X s φ) ∧
      ∫ ω, ξ ω * φ (X x (t + s) ω) ∂P =
        ∫ ω, ξ ω * GPhNGIDiffusion.OccupationCLT.semigroup P X s φ (X x t ω) ∂P :=
  GPhNGIDiffusion.OccupationCLT.MK.markov_proof M P B X hX φ hφ hb x t s ξ hξ hξb
