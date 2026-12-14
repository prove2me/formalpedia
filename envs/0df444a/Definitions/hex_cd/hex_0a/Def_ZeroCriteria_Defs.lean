-- Prove2me | Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
-- name    : ZeroCriteria_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T07:25:01.202058+00:00
-- url     : https://prove2.me/theorems/cd0ad297-7cc9-5ebf-a70e-5248a4404b06
-- title:
--   Nontrivial zeros, the critical line and right-half-strip rectangles
-- statement:
--   Definitions for zero-location criteria of $\zeta$ and Dirichlet $L$-functions. For $f:\mathbb C\to\mathbb C$:
--
--   1. a **nontrivial zero** of $f$ is $\rho$ with $f(\rho)=0$ and $0<\operatorname{Re}\rho<1$;
--   2. $f$ is **on the critical line** if every nontrivial zero has $\operatorname{Re}\rho=\tfrac12$;
--   3. the **rectangle** $R(\varepsilon,T)=\{s:\tfrac12+\varepsilon<\operatorname{Re}s<1-\varepsilon,\ |\operatorname{Im}s|<T\}$;
--   4. $f$ has **no right-rectangle zeros** if for all $0<\varepsilon<\tfrac14$, $T>0$ no nontrivial zero lies in $R(\varepsilon,T)$;
--   5. $f$ **reflects zeros** if $\rho\mapsto1-\rho$ preserves nontrivial zeros, and **reflects conjugate zeros** if $\rho\mapsto1-\bar\rho$ does;
--   6. **Dirichlet GRH**: for every $q\ge1$ and every $\chi$ mod $q$, $L(\cdot,\chi)$ is on the critical line; and its rectangle analogue for all $L(\cdot,\chi)$.
--
--   These predicates state RH-type properties; they assert nothing by themselves.
--
--   **Formalization Note** $L(s,\chi)$ is Mathlib's `DirichletCharacter.LFunction`; all predicates live in the namespace `ZeroCriteria`.
-- source:
--   mfala22ss, prime-endings proof route, package 3 (2026), project https://github.com/mfala22ss/prime-endings, file results/rh-zero-criteria/ZeroCriteria.lean, definitions

import Mathlib

namespace ZeroCriteria

/-- A nontrivial zero of an ordinary complex L-function: zero in the open
critical strip. Gamma-factor trivial zeros are outside this strip. -/
def NontrivialZero (f : ℂ → ℂ) (ρ : ℂ) : Prop :=
  f ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- All nontrivial zeros have real part exactly one half. -/
def OnCriticalLine (f : ℂ → ℂ) : Prop :=
  ∀ ρ, NontrivialZero f ρ → ρ.re = 1 / 2

/-- The rectangles used in the contour formulation, away from both ends of
the critical strip and from the possible pole at `s = 1`. -/
def Rectangle (ε T : ℝ) : Set ℂ :=
  {s | 1 / 2 + ε < s.re ∧ s.re < 1 - ε ∧ |s.im| < T}

/-- No nontrivial zero occurs in any right-half-strip rectangle. -/
def NoRightRectangleZeros (f : ℂ → ℂ) : Prop :=
  ∀ ε, 0 < ε → ε < 1 / 4 → ∀ T, 0 < T → ∀ ρ, NontrivialZero f ρ → ρ ∉ Rectangle ε T

/-- A function whose nontrivial zeros satisfy the reflection `ρ ↦ 1-ρ`. -/
def ReflectsZeros (f : ℂ → ℂ) : Prop :=
  ∀ ρ, NontrivialZero f ρ → NontrivialZero f (1 - ρ)

/-- The character-indexed formulation of the Dirichlet GRH. -/
def DirichletGRH : Prop :=
  ∀ ⦃q : ℕ⦄ [_inst : NeZero q] (χ : DirichletCharacter ℂ q),
    OnCriticalLine (DirichletCharacter.LFunction χ)

/-- Uniform exclusion of nontrivial zeros in the right half strip for every
Dirichlet L-function. -/
def NoDirichletRightRectangleZeros : Prop :=
  ∀ ⦃q : ℕ⦄ [_inst : NeZero q] (χ : DirichletCharacter ℂ q),
    NoRightRectangleZeros (DirichletCharacter.LFunction χ)

/-- The zero symmetry appropriate for arbitrary complex Dirichlet characters:
reflection toward the complex conjugate of `1 - ρ`. -/
def ReflectsConjugateZeros (f : ℂ → ℂ) : Prop :=
  ∀ ρ, NontrivialZero f ρ → NontrivialZero f (1 - starRingEnd ℂ ρ)

end ZeroCriteria


