-- Prove2me | solution 1 for analyticOnNhd_eq_of_eqOn_posReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:44:35.418677+00:00
-- url     : https://prove2.me/submissions/e72c1d04-699d-4ef2-a1a2-577ec816db6c

module
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Theorems.hex_b3.hex_c2.Thm_AnalyticOnNhd_eqOn_of_eventuallyEq_ofReal

set_option autoImplicit true
@[expose] public section
open Complex Set Filter
open scoped Topology
public section
noncomputable section
theorem _root_.solution {F G : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F univ) (hG : AnalyticOnNhd ℂ G univ)
    (hEq : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ)) : F = G := by
  have hEq' : ∀ᶠ x : ℝ in 𝓝 1, F (x : ℂ) = G (x : ℂ) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact hEq x hx
  have h := hF.eqOn_of_eventuallyEq_ofReal hG isPreconnected_univ (Set.mem_univ _) hEq'
  exact funext fun z => h (Set.mem_univ z)
