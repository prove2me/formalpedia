-- Prove2me | Definitions.hex_ef.hex_64.Def_MonotoneMVJump_CE_Base
-- name    : MonotoneMVJump_CE_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:50:59.185155+00:00
-- url     : https://prove2.me/theorems/ef64b367-2f5a-5c7c-8edf-eda102d32e73
-- title:
--   Counterexample market for Theorem 9: parameters, jump measure, Assumption 1
-- statement:
--   We fix the market coefficients of the counterexample: horizon $T=1$, interest rate $r=1$, mean return $\mu\equiv0$, diffusion volatility $\sigma\equiv0$, factor drift $a\equiv0$, factor volatility $b\equiv1$, correlations $\rho_W=0$, $\bar\rho_W=1$, and jump coefficient $\gamma(z,p)=|p|$. The Lévy measure is the discrete measure
--   $$\nu=\sum_{j\ge0}w_j\,\delta_{d_j},\qquad d_j=4^{j+1},\quad w_j=32^{-(j+1)},$$
--   for which
--   $$\int|p|\,\nu(dp)=\tfrac17,\qquad \int p^2\,\nu(dp)=1,\qquad \int|p|^3\,\nu(dp)=\infty .$$
--   The module verifies the moment identities, the standing positivity conditions ($\Sigma\equiv1$, $\lambda\equiv1$, $\beta\equiv1$), the regularity conditions of Proposition 1, an explicit Hopf–Cole solution $G(z,s)=-e^{1-s}$, and that Assumption 1 holds for every factor path.
--
--   The finite second moment makes the market satisfy all standing hypotheses of the paper, while the infinite third moment is what breaks the MMV admissibility requirement.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

/-- marks `d j = 4^(j+1)` -/
noncomputable def d (j : ℕ) : ℝ := (4 : ℝ) ^ (j + 1)

/-- real weights `32^{-(j+1)}` -/
noncomputable def wr (j : ℕ) : ℝ := (1 / 32 : ℝ) ^ (j + 1)

/-- weights `w j = 32^{-(j+1)}` -/
noncomputable def w (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (wr j)

/-- the Lévy measure `ν = Σ_j w_j δ_{d_j}` -/
noncomputable def nu : Measure ℝ := Measure.sum fun j => w j • Measure.dirac (d j)

lemma d_pos (j : ℕ) : 0 < d j := by unfold d; positivity

lemma d_ne_zero (j : ℕ) : d j ≠ 0 := (d_pos j).ne'

lemma wr_pos (j : ℕ) : 0 < wr j := by unfold wr; positivity

lemma d_injective : Function.Injective d := by
  intro i j h
  unfold d at h
  have := (pow_right_injective₀ (by norm_num : (0:ℝ) < 4) (by norm_num : (4:ℝ) ≠ 1)) h
  omega

lemma w_ne_top (j : ℕ) : w j ≠ ⊤ := ENNReal.ofReal_ne_top

lemma w_toReal (j : ℕ) : (w j).toReal = wr j := ENNReal.toReal_ofReal (wr_pos j).le

lemma lintegral_nu (f : ℝ → ℝ≥0∞) : ∫⁻ p, f p ∂nu = ∑' j, w j * f (d j) := by
  unfold nu
  rw [lintegral_sum_measure]
  congr 1; funext j
  rw [lintegral_smul_measure, lintegral_dirac]
  rfl

lemma nu_apply (A : Set ℝ) (hA : MeasurableSet A) : nu A = ∑' j, w j * A.indicator 1 (d j) := by
  rw [← lintegral_indicator_one hA, lintegral_nu]

/-- `w_j d_j^k = (4^k/32)^{j+1}` -/
lemma w_mul_d_pow (k j : ℕ) :
    w j * ENNReal.ofReal (d j ^ k) = ENNReal.ofReal (((4:ℝ) ^ k / 32) ^ (j + 1)) := by
  unfold w wr d
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [← pow_mul, mul_comm (j+1) k, pow_mul, ← mul_pow]
  congr 1; ring

lemma tsum_ofReal_geom (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    ∑' j : ℕ, ENNReal.ofReal (r ^ (j + 1)) = ENNReal.ofReal (r / (1 - r)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
    ((summable_geometric_of_lt_one h0 h1).mul_left r |>.congr (fun j => by ring))]
  congr 1
  rw [show (fun j : ℕ => r ^ (j + 1)) = fun j => r * r ^ j by funext j; ring]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 h1]
  ring

lemma lintegral_nu_pow (k : ℕ) :
    ∫⁻ p, ENNReal.ofReal (|p| ^ k) ∂nu = ∑' j : ℕ, ENNReal.ofReal (((4:ℝ) ^ k / 32) ^ (j + 1)) := by
  rw [lintegral_nu]
  congr 1; funext j
  rw [abs_of_pos (d_pos j), w_mul_d_pow]

lemma lintegral_nu_one : ∫⁻ p, ENNReal.ofReal (|p| ^ 1) ∂nu = ENNReal.ofReal (1 / 7) := by
  rw [lintegral_nu_pow, tsum_ofReal_geom _ (by norm_num) (by norm_num)]
  norm_num

lemma lintegral_nu_two : ∫⁻ p, ENNReal.ofReal (|p| ^ 2) ∂nu = 1 := by
  rw [lintegral_nu_pow, tsum_ofReal_geom _ (by norm_num) (by norm_num)]
  norm_num

lemma lintegral_nu_three : ∫⁻ p, ENNReal.ofReal (|p| ^ 3) ∂nu = ⊤ := by
  rw [lintegral_nu_pow]
  refine top_le_iff.mp ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    _ ≤ _ := ENNReal.tsum_le_tsum fun j => by
      rw [ENNReal.one_le_ofReal]
      exact one_le_pow₀ (by norm_num)

lemma nu_univ_lt_top : nu Set.univ < ⊤ := by
  have h := lintegral_nu_pow 0
  simp only [pow_zero, ENNReal.ofReal_one, lintegral_const, one_mul] at h
  rw [h, tsum_ofReal_geom _ (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_lt_top

instance : IsFiniteMeasure nu := ⟨nu_univ_lt_top⟩

lemma nu_zero : nu {0} = 0 := by
  rw [nu_apply _ (measurableSet_singleton 0)]
  simp [Set.indicator, d_ne_zero]

lemma integrable_sq : Integrable (fun p : ℝ => |p| ^ 2) nu := by
  rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Eventually.of_forall fun p => by positivity)]
  rw [lintegral_nu_two]; exact ENNReal.one_ne_top

lemma integrable_abs : Integrable (fun p : ℝ => |p|) nu := by
  rw [← lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Eventually.of_forall fun p => by positivity)]
  have := lintegral_nu_one
  simp only [pow_one] at this
  rw [this]; exact ENNReal.ofReal_ne_top

lemma integral_sq : ∫ p, |p| ^ 2 ∂nu = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => by positivity) (by fun_prop),
    lintegral_nu_two]
  simp

/-- `m₁ = ∫ |p| dν` -/
noncomputable def m1 : ℝ := ∫ p, |p| ∂nu

lemma m1_nonneg : 0 ≤ m1 := integral_nonneg fun p => abs_nonneg p

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The counterexample market. -/
noncomputable def mkt (P : Measure Ω) (W : ℝ≥0 → Ω → Fin 2 → ℝ) (N : Ω → Set (ℝ≥0 × ℝ)) :
    Market Ω where
  P := P
  W := W
  ν := nu
  N := N
  T := 1
  r := 1
  μ := fun _ => 0
  σ := fun _ => 0
  γ := fun _ p => |p|
  a := fun _ => 0
  b := fun _ => 1
  ρW := 0
  ρbarW := 1

variable (P : Measure Ω) (W : ℝ≥0 → Ω → Fin 2 → ℝ) (N : Ω → Set (ℝ≥0 × ℝ))

lemma mkt_m (z : ℝ) : (mkt P W N).m z = 1 := integral_sq

lemma mkt_Sig (z : ℝ) : (mkt P W N).Sig z = 1 := by
  unfold Market.Sig; rw [mkt_m]; simp [mkt]

lemma mkt_lam (z : ℝ) : (mkt P W N).lam z = 1 := by
  unfold Market.lam; rw [mkt_Sig]; simp [mkt]

lemma mkt_beta (z : ℝ) : (mkt P W N).beta z = 1 := by
  unfold Market.beta; rw [mkt_Sig, mkt_m]; simp [mkt]

lemma mkt_alpha (z : ℝ) : (mkt P W N).alpha z = 0 := by
  unfold Market.alpha; simp [mkt]

/-- `G(z,s) = -exp(1 - s)` -/
noncomputable def Gce : ℝ → ℝ → ℝ := fun _ s => -Real.exp (1 - s)

/-- `F(z,s) = 1 - s` -/
def Fce : ℝ → ℝ → ℝ := fun _ s => 1 - s

lemma dz_const (u : ℝ → ℝ) : dz (fun _ s => u s) = fun _ _ => 0 := by
  funext w s; unfold dz; simp

lemma dzz_const (u : ℝ → ℝ) : dzz (fun _ s => u s) = fun _ _ => 0 := by
  funext w s; unfold dzz; rw [dz_const]; simp

lemma dt_Fce : dt Fce = fun _ _ => -1 := by
  funext z s; unfold dt Fce
  have h : HasDerivAt (fun v : ℝ => 1 - v) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  exact h.deriv

lemma dt_Gce : dt Gce = fun _ s => Real.exp (1 - s) := by
  funext z s; unfold dt Gce
  have h : HasDerivAt (fun v : ℝ => -Real.exp (1 - v)) (-(Real.exp (1 - s) * (-1))) s := by
    have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    exact h1.exp.neg
  rw [h.deriv]; ring

lemma isHopfCole : IsHopfColeSolution (mkt P W N) Gce Fce where
  hopf_cole _ _ := rfl
  terminal_F _ := by simp [Fce, mkt]
  cont := by unfold Fce; exact (continuous_const.sub continuous_snd).continuousOn
  diff_t _ _ _ := by unfold Fce; fun_prop
  diff_z _ _ := by unfold Fce; fun_prop
  diff_zz _ _ := by
    show Differentiable ℝ fun w => dz (fun _ s => 1 - s) w _
    rw [dz_const]; fun_prop
  cont_t := by rw [dt_Fce]; exact continuousOn_const
  cont_z := by
    show ContinuousOn (Function.uncurry (dz (fun _ s => 1 - s))) _
    rw [dz_const]; exact continuousOn_const
  cont_zz := by
    show ContinuousOn (Function.uncurry (dzz (fun _ s => 1 - s))) _
    rw [dzz_const]; exact continuousOn_const
  bdd := by
    refine ⟨1, fun z => ⟨fun s hs => ?_, fun s _ => ?_, fun s _ => ?_⟩⟩
    · simp only [mkt, NNReal.coe_one, Set.mem_Icc] at hs
      unfold Fce; rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    · show |dz (fun _ s => 1 - s) z s| ≤ 1 ∧ |dzz (fun _ s => 1 - s) z s| ≤ 1
      rw [dz_const, dzz_const]; norm_num
    · rw [dt_Fce]; norm_num
  pde z s _ := by
    rw [dt_Gce, mkt_alpha, mkt_beta, mkt_lam]
    show _ + 0 * dz (fun _ s => -Real.exp (1 - s)) z s
      + 1 / 2 * (mkt P W N).b z ^ 2 * dzz (fun _ s => -Real.exp (1 - s)) z s
      - 1 * (mkt P W N).b z ^ 2 * dz (fun _ s => -Real.exp (1 - s)) z s ^ 2 / Gce z s
      + 1 * Gce z s = 0
    rw [dz_const, dzz_const]; simp [Gce]
  terminal _ := by simp [Gce, mkt]

lemma isGSolution : IsGSolution (mkt P W N) Gce := ⟨Fce, isHopfCole P W N⟩

lemma propOne : PropOneConditions (mkt P W N) where
  b_C1 := contDiff_const
  a_diff := differentiable_const _
  σ_diff := differentiable_const _
  m_diff := by
    have : (mkt P W N).m = fun _ => 1 := funext (mkt_m P W N)
    rw [this]; exact differentiable_const _
  b_sq_lb := ⟨1, one_pos, fun z => by simp [mkt]⟩
  bdd := ⟨1, fun z => by
    have hd : deriv (mkt P W N).b z = 0 := by simp [mkt]
    rw [hd, mkt_lam]; simp [mkt]⟩

lemma zeta_eq (w s : ℝ) : zeta (mkt P W N) Gce w s = 1 := by
  unfold zeta; rw [mkt_Sig]; simp [mkt]

lemma kappa_nonneg (Z : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : 0 ≤ kappa (mkt P W N) Gce Z s ω := by
  unfold kappa; rw [zeta_eq]
  have : 0 ≤ (mkt P W N).γ (Z s ω) (jumpL (mkt P W N).N ω s) := abs_nonneg _
  split_ifs <;> simp [this]

lemma assumption1 (t : ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) : Assumption1 (mkt P W N) Gce t Z :=
  Eventually.of_forall fun ω s _ _ => le_trans (by norm_num) (kappa_nonneg P W N Z _ ω)

end MonotoneMVJump.Compare.CE


