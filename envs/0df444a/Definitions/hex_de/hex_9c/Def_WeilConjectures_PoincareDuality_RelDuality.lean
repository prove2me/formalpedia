-- Prove2me | Definitions.hex_de.hex_9c.Def_WeilConjectures_PoincareDuality_RelDuality
-- name    : WeilConjectures_PoincareDuality_RelDuality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T15:59:41.681438+00:00
-- url     : https://prove2.me/theorems/de9c9b4c-cd32-56a0-acca-53f51a32626d
-- title:
--   Statements of Poincaré duality
-- statement:
--   For $X$ proper and locally projective over an algebraically closed field $K$ and $U\subset X$ open smooth of dimension $d$, with $\ell$ invertible in $K$:
--   - `HasConstructibleTraceDuality d`: there is a trace $H^{2d}(X,j_!\mathbb Q_\ell/\mathbb Z_\ell)\to\mathbb Q_\ell/\mathbb Z_\ell$ making the pairing perfect for all constructible $\ell$-torsion sheaves;
--   - `PoincareDim d`, `ConstructiblePoincareDim d`: duality for all such $X$, $U$ of dimension $d$;
--   - `FundamentalLemma d`: maps on $H^q_c$ of generator sheaves vanish on small neighbourhoods for $q\neq2d$.
-- source:
--   Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Poincaré Duality Theorem 1.13, p. 144 (PDF p. 160); the case of curves, proof of Lemma 1.14, pp. 146–147 (PDF pp. 162–163). Freitag–Kiehl, Etale Cohomology and the Weil Conjecture (1988), Ch. II, Fundamental Lemma 1.14, p. 145 (PDF p. 161), proof pp. 146–149 (PDF pp. 162–165). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a6.hex_58.Def_WeilConjectures_PoincareDuality_RelDualityChase

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Statements of Poincaré duality -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Defs

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

/-- There is a trace making the duality pairing perfect for constructible `ℓ`-torsion sheaves. -/
def HasConstructibleTraceDuality (d : ℕ) : Prop :=
  ∃ Tr : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj (qSh ℓ (openCompl i).toScheme)) (2 * d)
      →+ QlZl ℓ,
    ∀ F : SmallEtaleAbelianSheaf (openCompl i).toScheme, IsConstructibleTorsion F →
      (∃ N : ℕ, (ℓ ^ N) • 𝟙 F = 0) → TraceDuality ℓ i d Tr F

end Defs

/-- Poincaré duality in dimension `d` for constant coefficients. -/
def PoincareDim (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (ℓ : K) ≠ 0 →
    ∀ (Xb Zc : Scheme.{0}) (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]
      (_ : TraceFormula.Additivity.LocallyProjective K g)
      [SmoothOfRelativeDimension d (jCompl i ≫ g)], HasTraceDuality ℓ i d

/-- Poincaré duality in dimension `d` for constructible coefficients. -/
def ConstructiblePoincareDim (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (ℓ : K) ≠ 0 →
    ∀ (Xb Zc : Scheme.{0}) (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]
      (_ : TraceFormula.Additivity.LocallyProjective K g)
      [SmoothOfRelativeDimension d (jCompl i ≫ g)], HasConstructibleTraceDuality ℓ i d

/-- The fundamental lemma in dimension `d`. -/
def FundamentalLemma (d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K], (ℓ : K) ≠ 0 →
    ∀ (Xb Zc : Scheme.{0}) (g : Xb ⟶ Spec (.of K)) (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]
      (_ : TraceFormula.Additivity.LocallyProjective K g)
      [SmoothOfRelativeDimension d (jCompl i ≫ g)]
      (V : Scheme.{0}) (j : V ⟶ (openCompl i).toScheme) [Etale j] (ν : ℕ) (v : V),
      IsClosed ({v} : Set V) →
        ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : Etale h), IsAffine W ∧ v ∈ Set.range h ∧
          ∀ q, q ≠ 2 * d → hcMap i (shriekGenMap ℓ j h ν) q = 0

end WeilConjectures.PoincareDuality


