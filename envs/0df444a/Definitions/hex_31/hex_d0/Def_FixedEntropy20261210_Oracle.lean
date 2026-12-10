-- Prove2me | Definitions.hex_31.hex_d0.Def_FixedEntropy20261210_Oracle
-- name    : FixedEntropy20261210_Oracle
-- status  : Definition
-- author  : @Somehow
-- created : 2026-12-10T10:32:55.435094+00:00
-- url     : https://prove2.me/theorems/31d0119f-5026-541f-8c50-362a934f390b
-- title:
--   Fixed-negative-entropy simplex oracle and deterministic query rules
-- statement:
--   The domain is the closed probability simplex with $d$ coordinates. Its entropy reference is
--   $h(x)=\sum_j x_j\log x_j$, with the term at zero defined by continuity. For a relative-interior
--   query $x$ and a closed-simplex point $y$, the KL divergence is
--   $D_{\rm KL}(y,x)=\sum_j y_j\log(y_j/x_j)$.
--
--   A valid objective is continuous on the closed simplex. At each interior point it has a tangent
--   gradient with coordinate sum zero, and its affine remainder at any closed-simplex point belongs
--   to $[0,L D_{\rm KL}(y,x)]$. These inequalities give the convex, fixed-negative-entropy-smooth
--   class. A deterministic rule chooses any interior query from its complete previous history of
--   exact value and gradient pairs and returns any closed-simplex point after $T$ calls. An early
--   stopping rule can be padded with unused calls. The error is the objective value at the output
--   minus its minimum on the simplex. Achievability quantifies over all valid objectives after the
--   rule is chosen. Unavoidability produces a valid fixed objective for each given rule.
-- source:
--   Sharp first-order query bounds for fixed negative-entropy relative smoothness, v2 (10 December 2026), Introduction, oracle model and minimax error; Aguirre–Ostrovskii, Definition 1 and Theorem 1, https://arxiv.org/html/2607.27476v1#S1.

import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

noncomputable section

namespace FixedEntropy20261210

abbrev Point (d : ℕ) := Fin d → ℝ

def InSimplex {d : ℕ} (x : Point d) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1

def InInterior {d : ℕ} (x : Point d) : Prop :=
  (∀ j, 0 < x j) ∧ ∑ j, x j = 1

abbrev Simplex (d : ℕ) := {x : Point d // InSimplex x}
abbrev Interior (d : ℕ) := {x : Point d // InInterior x}

def Interior.toSimplex {d : ℕ} (x : Interior d) : Simplex d :=
  ⟨x.val, ⟨fun j => (x.property.1 j).le, x.property.2⟩⟩

noncomputable def kl {d : ℕ} (y : Simplex d) (x : Interior d) : ℝ :=
  ∑ j, y.val j * Real.log (y.val j / x.val j)

structure Oracle (d : ℕ) where
  value : Simplex d → ℝ
  tangentGradient : Interior d → Point d

def EntropySmooth {d : ℕ} (L : ℝ) (F : Oracle d) : Prop :=
  Continuous F.value ∧
    ∀ x : Interior d, (∑ j, F.tangentGradient x j = 0) ∧
      ∀ y : Simplex d,
        let remainder := F.value y - F.value x.toSimplex -
          ∑ j, F.tangentGradient x j * (y.val j - x.val j)
        0 ≤ remainder ∧ remainder ≤ L * kl y x

abbrev Reply (d : ℕ) := ℝ × Point d

structure Rule (d : ℕ) where
  query : List (Reply d) → Interior d
  output : List (Reply d) → Simplex d

def transcript {d : ℕ} (rule : Rule d) (F : Oracle d) : ℕ → List (Reply d)
  | 0 => []
  | t + 1 =>
      let past := transcript rule F t
      let x := rule.query past
      past ++ [(F.value x.toSimplex, F.tangentGradient x)]

noncomputable def error {d : ℕ} (rule : Rule d) (F : Oracle d) (T : ℕ) : ℝ :=
  F.value (rule.output (transcript rule F T)) - sInf (Set.range F.value)

def Achievable (d T : ℕ) (L bound : ℝ) : Prop :=
  ∃ rule : Rule d, ∀ F : Oracle d, EntropySmooth L F → error rule F T ≤ bound

def Unavoidable (d T : ℕ) (L bound : ℝ) : Prop :=
  ∀ rule : Rule d, ∃ F : Oracle d, EntropySmooth L F ∧ bound ≤ error rule F T

def TightAtScale (power : ℕ) (rate : ℕ → ℝ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ c C : ℝ, ∃ T₀ : ℕ, 0 < c ∧ 0 < C ∧
      ∀ (d T : ℕ) (L : ℝ), 2 ≤ d → 1 ≤ T → T₀ ≤ T → 0 < L →
        a * (T : ℝ)^power ≤ d → (d : ℝ) ≤ b * (T : ℝ)^power →
          Unavoidable d T L (c * rate T L) ∧ Achievable d T L (C * rate T L)

end FixedEntropy20261210


