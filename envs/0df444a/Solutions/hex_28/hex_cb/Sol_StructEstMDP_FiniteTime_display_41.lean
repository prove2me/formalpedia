-- Prove2me | solution 1 for StructEstMDP.FiniteTime.display_41
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:59:54.088672+00:00
-- url     : https://prove2.me/submissions/06fb38a3-456e-45df-9d84-4d52ebbf1368

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_d6.hex_f5.Def_StructEstMDP_FiniteTime_Setting
import Theorems.hex_37.hex_d3.Thm_StructEstMDP_FiniteTime_lemma_6
import Theorems.hex_5d.hex_48.Thm_StructEstMDP_FiniteTime_lemma_7
import Theorems.hex_b0.hex_1e.Thm_StructEstMDP_FiniteTime_display_40
import Theorems.hex_71.hex_12.Thm_StructEstMDP_FiniteTime_optQ_lipschitz

open FoundationsML.ReinforcementLearning MeasureTheory StructEstMDP.FiniteTime

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (P : S → A → S → ℝ) (ρ : S → ℝ) (γ : ℝ)
    (hP : IsTransitionKernel P) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {p : ℕ} (r : S → A → EuclideanSpace ℝ (Fin p) → ℝ) (Lr Lg : ℝ)
    (h3 : Assumption3 r Lr Lg)
    {m : ℕ} (D : Fin m → Traj S A)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (Pr : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (α ε : ℝ) (hα : 0 ≤ α) (θ₀ : EuclideanSpace ℝ (Fin p)) (π₀ : S → A → ℝ)
    (θ : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (π Qhat : ℕ → Ω → S → A → ℝ)
    (τE τA : ℕ → Ω → Traj S A)
    (hrun : IsMLIRLRun P γ ρ r D Pr ℱ α ε θ₀ π₀ θ π Qhat τE τA)
    (k : ℕ) (ω : Ω) :
    supNorm (softQ P γ r (θ (k + 1) ω) (π (k + 1) ω) - optQ P γ r (θ (k + 1) ω)) ≤
      γ * supNorm (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π k ω)) +
        2 * γ * ε / (1 - γ) + 4 * α * (Lr / (1 - γ)) ^ 2 := by
  have hsm : ∀ w : S → A → ℝ, IsPolicy (softmax w) := by
    intro w s
    have hpos : 0 < ∑ b, Real.exp (w s b) :=
      Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
    refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
    simp only [softmax, ← Finset.sum_div]
    exact div_self hpos.ne'
  have hpol : ∀ j, IsPolicy (π j ω) := by
    intro j
    cases j with
    | zero => rw [hrun.init_policy ω]; exact hrun.init_isPolicy
    | succ j => rw [hrun.policy_improve j ω]; exact hsm _
  have hle_sup : ∀ (f : S → A → ℝ) (s : S) (a : A), |f s a| ≤ supNorm f := by
    intro f s a
    exact Finset.le_sup' (fun x : S × A => |f x.1 x.2|) (Finset.mem_univ (s, a))
  set Lq := Lr / (1 - γ) with hLq
  set d := ‖θ k ω - θ (k + 1) ω‖ with hd
  have hLq0 : 0 ≤ Lq := div_nonneg h3.1.le (by linarith)
  have hdle : d ≤ 2 * α * Lq := by
    have hupd := hrun.reward_update k ω
    have e : θ k ω - θ (k + 1) ω =
        -(α • (hGrad γ r (θ k ω) (τE k ω) - hGrad γ r (θ k ω) (τA k ω))) := by
      rw [hupd]; abel
    rw [hd, e, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hα]
    have := display_40 γ hγ0 hγ1 r Lr Lg h3 (θ k ω) (τE k ω) (τA k ω)
    nlinarith
  have h7 := (lemma_7 P γ hP hγ0 hγ1 r (θ k ω) (π k ω) (hpol k) (Qhat k ω) ε
    (hrun.policy_eval k ω)).2
  rw [← hrun.policy_improve k ω] at h7
  have hsup_le : ∀ (f : S → A → ℝ) (c : ℝ), (∀ s a, |f s a| ≤ c) → supNorm f ≤ c :=
    fun f c h => Finset.sup'_le _ _ (fun x _ => h x.1 x.2)
  refine hsup_le _ _ (fun s a => ?_)
  simp only [Pi.sub_apply]
  have h6 := lemma_6 P γ hP hγ0 hγ1 r Lr Lg h3 (π (k + 1) ω) (hpol (k + 1)) (θ k ω) (θ (k + 1) ω) s a
  have hL := optQ_lipschitz P γ hP hγ0 hγ1 r Lr Lg h3 (θ k ω) (θ (k + 1) ω) s a
  have hmid := hle_sup (optQ P γ r (θ k ω) - softQ P γ r (θ k ω) (π (k + 1) ω)) s a
  simp only [Pi.sub_apply] at hmid
  have htri : |softQ P γ r (θ (k + 1) ω) (π (k + 1) ω) s a - optQ P γ r (θ (k + 1) ω) s a| ≤
      |softQ P γ r (θ k ω) (π (k + 1) ω) s a - softQ P γ r (θ (k + 1) ω) (π (k + 1) ω) s a| +
      |optQ P γ r (θ k ω) s a - softQ P γ r (θ k ω) (π (k + 1) ω) s a| +
      |optQ P γ r (θ k ω) s a - optQ P γ r (θ (k + 1) ω) s a| := by
    have e : softQ P γ r (θ (k + 1) ω) (π (k + 1) ω) s a - optQ P γ r (θ (k + 1) ω) s a =
        -(softQ P γ r (θ k ω) (π (k + 1) ω) s a - softQ P γ r (θ (k + 1) ω) (π (k + 1) ω) s a) -
        (optQ P γ r (θ k ω) s a - softQ P γ r (θ k ω) (π (k + 1) ω) s a) +
        (optQ P γ r (θ k ω) s a - optQ P γ r (θ (k + 1) ω) s a) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans ?_) le_rfl
    rw [abs_neg]
  rw [← hLq, ← hd] at h6 hL
  have : Lq * d ≤ Lq * (2 * α * Lq) := mul_le_mul_of_nonneg_left hdle hLq0
  nlinarith
