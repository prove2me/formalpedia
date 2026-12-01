-- Prove2me | Definitions.hex_a1.hex_fb.Def_MonotoneMVJump_CE_Std
-- name    : MonotoneMVJump_CE_Std
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:54:12.545777+00:00
-- url     : https://prove2.me/theorems/a1fb0dab-fbc1-5831-9970-0bd78871db22
-- title:
--   The counterexample market satisfies the standing assumptions
-- statement:
--   The market built on the counterexample space satisfies all standing hypotheses of the paper: $\mathbb P$ is a probability measure, $W$ is a standard Brownian motion with increments independent of the market filtration, $N$ is an $(\mathcal F_t)$-Poisson random measure, $W$ and $N$ are independent, and the coefficient conditions hold.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_6e.hex_f0.Def_MonotoneMVJump_CE_Space
import Definitions.hex_5d.hex_6c.Def_MonotoneMVJump_CE_Ito

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

variable {Ωp : Type} [MeasurableSpace Ωp] {μp : Measure Ωp} [IsProbabilityMeasure μp]
  (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)
  (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
  (hd : IsPoissonPointFamily K X mI μp)
include hK hX hd

omit hK hX hd [IsProbabilityMeasure μp] in
lemma measurable_filt_W0 (t : ℝ≥0) : Measurable[(M0 μp K X).filt t] (W0 t) :=
  Measurable.of_comap_le (le_inf (measurable_W0 t).comap_le
    ((le_iSup₂ (f := fun u (_ : u ≤ t) => MeasurableSpace.comap ((M0 μp K X).W u) inferInstance)
      t le_rfl).trans le_sup_left))

lemma incHyp_W0 (j : Fin 2) :
    IncHyp (M0 μp K X).filt (P0 μp) (fun u ω => (M0 μp K X).W u ω j) where
  meas t := ((measurable_pi_apply j).comp (measurable_filt_W0 K X t)).stronglyMeasurable
  indep a b hab := by
    have hinc : MeasurableSpace.comap (fun x => brownian b x - brownian a x) inferInstance ≤
        (inferInstance : MeasurableSpace Path) :=
      ((measurable_brownian b).sub (measurable_brownian a)).comap_le
    fin_cases j
    · have hI := indep_prod3 gaussianLimit gaussianLimit μp hinc (σB_le a) bot_le (σB_le a)
        bot_le (σN_le K X hK hX hd (Set.Iic a ×ˢ Set.univ)) (path_indep_inc hab) (indep_bot_left _)
        (indep_bot_left _)
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_)
        (filt_le μp K X hK hX a)
      have : (fun ω : Ω0 Ωp => (M0 μp K X).W b ω 0 - (M0 μp K X).W a ω 0)
          = (fun x => brownian b x - brownian a x) ∘ (fun ω => ω.1) := rfl
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this, ← MeasurableSpace.comap_comp]
      exact le_sup_left.trans le_sup_left
    · have hI := indep_prod3 gaussianLimit gaussianLimit μp bot_le (σB_le a) hinc (σB_le a)
        bot_le (σN_le K X hK hX hd (Set.Iic a ×ˢ Set.univ)) (indep_bot_left _) (path_indep_inc hab)
        (indep_bot_left _)
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_)
        (filt_le μp K X hK hX a)
      have : (fun ω : Ω0 Ωp => (M0 μp K X).W b ω 1 - (M0 μp K X).W a ω 1)
          = (fun x => brownian b x - brownian a x) ∘ (fun ω => ω.2.1) := rfl
      simp only [Fin.mk_one, Fin.isValue]
      rw [this, ← MeasurableSpace.comap_comp]
      exact le_sup_right.trans le_sup_left
  mean a b hab := by
    fin_cases j
    · exact ((path_inc_law a b hab).comp (mp1 μp).hasLaw).integral_eq.trans
        integral_id_gaussianReal
    · exact ((path_inc_law a b hab).comp (mp2 μp).hasLaw).integral_eq.trans
        integral_id_gaussianReal
  sq a b hab := by
    rw [← NNReal.coe_sub hab, ← gauss_sq]
    fin_cases j
    · exact ((path_inc_law a b hab).comp (mp1 μp).hasLaw).lintegral_comp
        (f := fun y : ℝ => ‖y‖ₑ ^ 2) (by fun_prop)
    · exact ((path_inc_law a b hab).comp (mp2 μp).hasLaw).lintegral_comp
        (f := fun y : ℝ => ‖y‖ₑ ^ 2) (by fun_prop)

lemma standing_M0 : (M0 μp K X).Standing where
  prob := by show IsProbabilityMeasure (P0 μp); infer_instance
  brownian := isStdBrownian_W0 μp
  poisson := isFPoisson_M0 K X hK hX hd
  finite_ν := by show IsFiniteMeasure nu; infer_instance
  no_zero_mark := nu_zero
  indep := standing_indep_M0 K X hK hX hd
  μ_cont := continuous_const
  σ_cont := continuous_const
  a_cont := continuous_const
  b_cont := continuous_const
  γ_meas := by show Measurable fun q : ℝ × ℝ => |q.2|; fun_prop
  γ_cont := fun _ => continuous_const
  γ_gt := fun _ p => by show -1 < |p|; linarith [abs_nonneg p]
  γ_sq := fun _ => integrable_sq
  rho := by show (0 : ℝ) ^ 2 + 1 ^ 2 = 1; norm_num
  Sig_pos := fun z => by rw [M0, mkt_Sig]; norm_num
  lam_pos := fun z => by rw [M0, mkt_lam]; norm_num
  beta_pos := fun z => by rw [M0, mkt_beta]; norm_num

end MonotoneMVJump.Compare.CE


