-- Prove2me | Definitions.hex_a1.hex_a5.Def_AirrW2NonShannonStar
-- name    : AirrW2NonShannonStar
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-18T18:27:48.090838+00:00
-- url     : https://prove2.me/theorems/a1a528f5-c45f-5ea9-b497-d9828b3e5402
-- title:
--   Finite 4-Variable Joint Distributions, Shannon Entropy, CMI, and Ingleton Expression
-- statement:
--   Exact Mathlib definitions of finite discrete 4-variable joint distributions `JointDist4 A B C D`, Shannon entropy $H(q) = -\sum q(x)\log q(x)$, marginal entropies, conditional mutual informations $I(X;Y\mid Z)$, and the Ingleton expression $\mathrm{Ing}(A,B;C,D) = I(A;B\mid C) + I(A;B\mid D) + I(C;D) - I(A;B)$.
--
--   **Formalization Note** Open-frontier formalization challenge for AIRR.SCIENCE record [`ARR-2026-2S971N6HCZ8ZRSK1`](https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-2S971N6HCZ8ZRSK1, https://airr.science/papers/ARR-2026-2S971N6HCZ8ZRSK1/ (definitions)

/-
  AIRR.SCIENCE Open-Frontier Wave #2 (ARR-2026-2S971N6HCZ8ZRSK1)
  4-Variable Non-Shannon Inequality (*) with Ratio 14/5 from a 9-Variable Copy Program
  Apache-2.0 — Lluis Eriksson (2026)
-/
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AirrW2NonShannonStar

open Finset

/-- A finite discrete joint probability distribution on four random variables `(A, B, C, D)`. -/
structure JointDist4 (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D] where
  p : A × B × C × D → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_one : ∑ x : A × B × C × D, p x = 1

/-- Shannon entropy functional `H(q) = -∑ x, q(x) * log(q(x))` (using `0 * log 0 = 0`). -/
noncomputable def shannonH {α : Type} [Fintype α] (q : α → ℝ) : ℝ :=
  - ∑ x : α, q x * Real.log (q x)

section Entropies
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

noncomputable def H_A (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun a : A => ∑ b : B, ∑ c : C, ∑ d : D, μ.p (a, b, c, d))

noncomputable def H_B (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun b : B => ∑ a : A, ∑ c : C, ∑ d : D, μ.p (a, b, c, d))

noncomputable def H_C (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun c : C => ∑ a : A, ∑ b : B, ∑ d : D, μ.p (a, b, c, d))

noncomputable def H_D (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun d : D => ∑ a : A, ∑ b : B, ∑ c : C, μ.p (a, b, c, d))

noncomputable def H_AB (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : A × B => ∑ c : C, ∑ d : D, μ.p (x.1, x.2, c, d))

noncomputable def H_AC (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : A × C => ∑ b : B, ∑ d : D, μ.p (x.1, b, x.2, d))

noncomputable def H_AD (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : A × D => ∑ b : B, ∑ c : C, μ.p (x.1, b, c, x.2))

noncomputable def H_BC (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : B × C => ∑ a : A, ∑ d : D, μ.p (a, x.1, x.2, d))

noncomputable def H_BD (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : B × D => ∑ a : A, ∑ c : C, μ.p (a, x.1, c, x.2))

noncomputable def H_CD (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : C × D => ∑ a : A, ∑ b : B, μ.p (a, b, x.1, x.2))

noncomputable def H_ABC (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : A × B × C => ∑ d : D, μ.p (x.1, x.2.1, x.2.2, d))

noncomputable def H_ABD (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : A × B × D => ∑ c : C, μ.p (x.1, x.2.1, c, x.2.2))

noncomputable def H_ACD (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : A × C × D => ∑ b : B, μ.p (x.1, b, x.2.1, x.2.2))

noncomputable def H_BCD (μ : JointDist4 A B C D) : ℝ :=
  shannonH (fun x : B × C × D => ∑ a : A, μ.p (a, x.1, x.2.1, x.2.2))

noncomputable def I_AB (μ : JointDist4 A B C D) : ℝ := H_A μ + H_B μ - H_AB μ
noncomputable def I_CD (μ : JointDist4 A B C D) : ℝ := H_C μ + H_D μ - H_CD μ
noncomputable def I_AB_C (μ : JointDist4 A B C D) : ℝ := H_AC μ + H_BC μ - H_C μ - H_ABC μ
noncomputable def I_AB_D (μ : JointDist4 A B C D) : ℝ := H_AD μ + H_BD μ - H_D μ - H_ABD μ
noncomputable def I_AC_B (μ : JointDist4 A B C D) : ℝ := H_AB μ + H_BC μ - H_B μ - H_ABC μ
noncomputable def I_BC_A (μ : JointDist4 A B C D) : ℝ := H_AB μ + H_AC μ - H_A μ - H_ABC μ
noncomputable def I_AD_B (μ : JointDist4 A B C D) : ℝ := H_AB μ + H_BD μ - H_B μ - H_ABD μ
noncomputable def I_BD_A (μ : JointDist4 A B C D) : ℝ := H_AB μ + H_AD μ - H_A μ - H_ABD μ
noncomputable def I_CD_A (μ : JointDist4 A B C D) : ℝ := H_AC μ + H_AD μ - H_A μ - H_ACD μ
noncomputable def I_CD_B (μ : JointDist4 A B C D) : ℝ := H_BC μ + H_BD μ - H_B μ - H_BCD μ
noncomputable def I_AC_D (μ : JointDist4 A B C D) : ℝ := H_AD μ + H_CD μ - H_D μ - H_ACD μ
noncomputable def I_BC_D (μ : JointDist4 A B C D) : ℝ := H_BD μ + H_CD μ - H_D μ - H_BCD μ

/-- The Ingleton expression `Ing(A,B; C,D) = I(A;B|C) + I(A;B|D) + I(C;D) - I(A;B)`. -/
noncomputable def ingleton (μ : JointDist4 A B C D) : ℝ :=
  I_AB_C μ + I_AB_D μ + I_CD μ - I_AB μ

end Entropies

/-- Matúš's first infinite family (2007) CMI-to-Ingleton ratio `ρ_Mat(s) = (s^2 + s + 1) / s`. -/
noncomputable def matusRatio (s : ℕ) : ℝ := ((s : ℝ) ^ 2 + (s : ℝ) + 1) / (s : ℝ)

end AirrW2NonShannonStar


