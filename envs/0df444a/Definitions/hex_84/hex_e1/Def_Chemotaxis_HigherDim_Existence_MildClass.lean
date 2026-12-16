-- Prove2me | Definitions.hex_84.hex_e1.Def_Chemotaxis_HigherDim_Existence_MildClass
-- name    : Chemotaxis_HigherDim_Existence_MildClass
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:11:42.267488+00:00
-- url     : https://prove2.me/theorems/84e1a027-1457-5a69-a036-5111a1aa4f07
-- title:
--   Positive Mild Solution Class
-- statement:
--   For fixed Neumann heat evolution on $\Omega$, parameters and initial datum $f\in C(K)$ with $K=\overline{\Omega}$, the stated conditions on a mild trajectory $U$ are
--
--   $$
--   U(0)=f,\qquad U|_{[0,T)}\in C([0,T),C(K)),\qquad U(t)(x)>0\quad\text{for every }t\in[0,T)\text{ and }x\in K.
--   $$
--
--   These conditions fix the initial trace, require continuity in the value space including at the initial time, and impose strict positivity on the closure throughout the half-open interval without prescribing a trace at $T$.
-- source:
--   Chemotaxis/HigherDim/Existence/MildClass.lean, lines 20-42, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_f2.hex_09.Def_Chemotaxis_HigherDim_Existence_Nonlinearity
import Mathlib

set_option maxSynthPendingDepth 3

section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- A positive mild solution on the half-open interval used by the final predicate. -/
structure IsMildSolution (H : NeumannHeat Ω φ) (P : Parameters)
    (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω) : Prop where
  /-- The exact initial value. -/
  initial : U 0 = f
  /-- Value-space continuity includes the initial time. -/
  continuous : ContinuousOn U (Ico 0 T)
  /-- Strict positivity on the entire half-open interval. -/
  positive : ∀ t ∈ Ico 0 T, ∀ x : ↥(closure Ω), 0 < U t x
  /-- First-order regularity at positive times. -/
  c1 : ∀ t ∈ Ioo 0 T, C1Regular Ω (ambient Ω (U t))
  /-- Positive-time continuity in the concrete first-order norm. -/
  c1_continuous : ∀ t ∈ Ioo 0 T,
    Tendsto (fun s => c1Norm Ω (ambient Ω (U s - U t)))
      (𝓝[Ioo 0 T] t) (𝓝 0)
  /-- The initial gradient singularity is at most the heat scale on every prefix. -/
  weighted : ∀ S : ℝ, 0 < S → S < T →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 S,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A
  /-- The exact value-space Duhamel equation. -/
  mild : ∀ t ∈ Ico 0 T,
    U t = H.op t f +
      ∫ s in Ioo (0 : ℝ) t, H.op (t - s) (nonlinearForcing H P (U s))
end
end Chemotaxis.HigherDim.Existence
end


