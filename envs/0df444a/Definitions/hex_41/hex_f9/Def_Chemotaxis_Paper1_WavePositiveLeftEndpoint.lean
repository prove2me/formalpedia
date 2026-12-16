-- Prove2me | Definitions.hex_41.hex_f9.Def_Chemotaxis_Paper1_WavePositiveLeftEndpoint
-- name    : Chemotaxis_Paper1_WavePositiveLeftEndpoint
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:56:26.26711+00:00
-- url     : https://prove2.me/theorems/41f90d92-836a-515a-b345-0542f8a04b5b
-- title:
--   Translation invariance of the whole-line elliptic response
-- statement:
--   For every continuous, uniformly bounded function $f$ on $\mathbb R$ and every $a\in\mathbb R$, the translate $T_af$ given by $(T_af)(x)=f(x+a)$ is continuous and uniformly bounded. For every model parameter set and every nonnegative, continuous, uniformly bounded profile $U$ on $\mathbb R$, the whole-line elliptic convolution $\mathcal E$ satisfies
--   $$
--   \mathcal E[T_aU](x)=\mathcal E[U](x+a)\qquad\text{for all }a,x\in\mathbb R.
--   $$
--   The same identity is stated as equality of functions for each $a$.
--
--   These facts permit spatial translation of the wave profile and its frozen elliptic response together without changing the relation between them.
-- source:
--   Chemotaxis/Paper1/WavePositiveLeftEndpoint.lean, lines 12-40, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_b9.hex_be.Def_Chemotaxis_Paper1_WaveEllipticMono
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem isCUnifBdd_comp_add_const
    {f : ℝ → ℝ} (hf : IsCUnifBdd f) (a : ℝ) :
    IsCUnifBdd (fun x => f (x + a)) := by
  refine ⟨hf.1.comp (continuous_id.add continuous_const), ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  exact ⟨B, fun x => hB (x + a)⟩
/-- The whole-line elliptic convolution commutes with translations. -/
theorem frozenElliptic_comp_add_const
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a x : ℝ) :
    frozenElliptic p (fun y => U (y + a)) x =
      frozenElliptic p U (x + a) := by
  rw [frozenElliptic_eq_translated_integral p (isCUnifBdd_comp_add_const hU a)
      (fun y => hU0 (y + a)),
    frozenElliptic_eq_translated_integral p hU hU0]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards with t
  congr 2
  ring_nf
theorem frozenElliptic_comp_add_const_fun
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x) (a : ℝ) :
    frozenElliptic p (fun y => U (y + a)) =
      fun x => frozenElliptic p U (x + a) := by
  funext x
  exact frozenElliptic_comp_add_const p hU hU0 a x
end Chemotaxis.Paper1
end
end


