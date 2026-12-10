-- Prove2me | Definitions.hex_6f.hex_fc.Def_SymQStabStructure
-- name    : SymQStabStructure
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-10T00:23:51.152735+00:00
-- url     : https://prove2.me/theorems/6ffc5b60-5f3e-5313-af72-8cf34ffa256a
-- statement:
--   The structural layer of the SymQStab mission: the correlation radii R_* and R_star that delimit the manuscript's four regimes, the two statement schemes DictatorInequality and EqualityOnlyDictators, the monotone rearrangement predicate, the level-one Fourier data, the q = 9 reduction target MonotoneQ9Strict, the explicit 37-slab interior partition of Section 4.11, the slab gluing principle, and the interior/exterior split of Section 4.8. Definitions only; the proofs are the mission's theorem cards.
-- source:
--   https://arxiv.org/abs/2612.11578

import Mathlib
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

/-!
# SymQStab: the proof architecture (regime radii and the `q = 9` interior machinery)

This module carries the **structural layer** of the mission that formalizes

  A. Javanmard, V. Mirrokni and D. P. Woodruff,
  *A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9]*,
  arXiv:2612.11578.

It adds to the trusted specification `Definitions.Def_SymQStabSpec` the quantities that the
paper's *proof architecture* is built on:

* the two radii that delimit the correlation regimes of Section 4,
* the two statement schemes `DictatorInequality R` and `EqualityOnlyDictators R` of
  Section 4.1 (the `q = 1/2` statement schemes of the manuscript),
* the monotone rearrangement predicate of Section 4.1 (Lemma 4.4),
* the level-one Fourier data (Walsh character, Fourier coefficient, level-one weight) used by the
  interior machinery of Sections 4.9-4.11,
* the `q = 9` strict-stability target `MonotoneQ9Strict` (Section 4.7, the reduction target
  of the whole `q = 9` proof),
* the `37`-slab interior partition of Section 4.11 as the explicit list `Q9Slabs`
  (the manuscript's slabs `00..36`, i.e. the interval `[3/20, 15/16]`),
* the transitivity glue that stitches consecutive slabs together, and
* the interior / exterior split of Section 4.8.

Nothing here is proved; these are the shared interfaces that the mission's theorem cards and
sketches refer to.
-/

namespace SymQStab.Structure

/-! ## Monotonicity (the monotone rearrangement of Section 4.1, Lemma 4.4) -/

/-- `f` is **monotone** in the product order: `x ≤ y` coordinatewise implies `f x ≤ f y`.
The monotone rearrangement of Section 4.1 reduces the `q = 1/2` and `q = 9` proofs to
monotone balanced Boolean functions. -/
def IsMonotone {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x y : Fin N → Bool, (∀ i, x i ≤ y i) → f x ≤ f y

/-! ## Level-one Fourier data (Sections 4.9-4.11) -/

/-- The Walsh character `χ_S(x) = ∏_{i ∈ S} x_i`, with `true ↦ 1` and `false ↦ -1`. -/
def chi {N : ℕ} (S : Finset (Fin N)) (x : Fin N → Bool) : ℝ :=
  ∏ i ∈ S, if x i then 1 else -1

/-- The Fourier coefficient `f̂(S) = E[f · χ_S]`. -/
noncomputable def fc {N : ℕ} (f : (Fin N → Bool) → ℝ) (S : Finset (Fin N)) : ℝ :=
  SymQStab.Spec.expect (fun x => f x * chi S x)

/-- The level-one weight `W_1(f) = Σ_i f̂({i})²`. -/
noncomputable def W1 {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ i, fc f {i} ^ 2

/-! ## The correlation radii of Section 4.1 -/

/-- `R_old = √(1 - ((11139/10000)² - 1)²) ≈ 0.97058140`.
This is the **`R_*` of the manuscript** (Section 4.1): the correlation at which the
`D`-profile reaches `11139/10000`, and the endpoint of the moderate-to-high regime
`13/25 ≤ |ρ| ≤ R_*`. -/
noncomputable def R_old : ℝ :=
  Real.sqrt (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2)

/-- `R_star = √974422714959 / 10⁶ ≈ 0.98712852`: a slightly larger radius at which the
`D`-profile reaches `1077/1000`. It bounds the region certified by the same machinery. -/
noncomputable def R_star : ℝ :=
  Real.sqrt 974422714959 / 10 ^ 6

/-! ## The two statement schemes of Section 4.1 -/

/-- The dictator inequality up to radius `R`: for every `N`, every balanced bounded
`f : {-1,1}^N → [-1,1]` and every `ρ` with `|ρ| ≤ R`, `Δ_ρ(f) ≥ 0`. -/
def DictatorInequality (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    SymQStab.Spec.IsBalanced f → SymQStab.Spec.IsBounded f → |ρ| ≤ R →
      0 ≤ SymQStab.Spec.deficit ρ f

/-- The equality cases up to radius `R`: for every `N`, every balanced bounded `f` and every
`ρ` with `0 < |ρ| ≤ R`, `Δ_ρ(f) = 0` holds if and only if `f` is a dictator. -/
def EqualityOnlyDictators (R : ℝ) : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    SymQStab.Spec.IsBalanced f → SymQStab.Spec.IsBounded f → 0 < |ρ| → |ρ| ≤ R →
      (SymQStab.Spec.deficit ρ f = 0 ↔ SymQStab.Spec.IsDictator f)

/-- **Regime I** (Section 4.2): the dictator inequality for `|ρ| ≤ 1/4`. -/
def HalfOrderQuarter : Prop :=
  DictatorInequality (1 / 4)

/-- The equality cases of Regime I. -/
def HalfOrderQuarterEquality : Prop :=
  EqualityOnlyDictators (1 / 4)

/-- The dictator inequality for `|ρ| ≤ R_old` (the manuscript's `R_*`). -/
def HalfOrderOld : Prop :=
  DictatorInequality R_old

/-- The equality cases for `|ρ| ≤ R_old`. -/
def HalfOrderOldEquality : Prop :=
  EqualityOnlyDictators R_old

/-- The dictator inequality for `|ρ| ≤ R_star`. -/
def HalfOrderStar : Prop :=
  DictatorInequality R_star

/-- The equality cases for `|ρ| ≤ R_star`. -/
def HalfOrderStarEquality : Prop :=
  EqualityOnlyDictators R_star

/-! ## The `q = 9` reduction target and the interior machinery -/

/-- **The `q = 9` strict-stability target** (Section 4.7, `MonotoneQ9Strict`): for every
`N ≥ 0`, every balanced monotone Boolean non-dictator `g` and every `0 < ρ < 1`,
`E[F_9(T_ρ g)] < F_9(ρ)`. The whole `q = 9` proof reduces to this proposition. -/
def MonotoneQ9Strict : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    SymQStab.Spec.IsBalanced g → SymQStab.Spec.IsBoolean g → IsMonotone g →
    ¬ SymQStab.Spec.IsDictator g → 0 < ρ → ρ < 1 →
      SymQStab.Spec.expect (fun x => SymQStab.Spec.F9 (SymQStab.Spec.noiseOp ρ g x)) <
        SymQStab.Spec.F9 ρ

/-- The strict `q = 9` inequality on the correlation slab `[rLo, rHi]`, restricted to
balanced monotone Boolean non-dictators. The `37` slabs of Section 4.11 are the instances of
this scheme. -/
def MonotoneSlabStrict (rLo rHi : ℝ) : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    SymQStab.Spec.IsBalanced g → SymQStab.Spec.IsBoolean g → IsMonotone g →
    ¬ SymQStab.Spec.IsDictator g → rLo ≤ ρ → ρ ≤ rHi →
      SymQStab.Spec.expect (fun x => SymQStab.Spec.F9 (SymQStab.Spec.noiseOp ρ g x)) <
        SymQStab.Spec.F9 ρ

/-- The `37`-slab interior partition of Section 4.11, as explicit consecutive rational
endpoints of the interior interval `[3/20, 15/16]`. Slab `k` (as in the manuscript) runs
from entry `k` to entry `k+1`. -/
noncomputable def Q9Slabs : List (ℝ × ℝ) :=
  [ (3 / 20, 1 / 4), (1 / 4, 17 / 50), (17 / 50, 2 / 5),
    (2 / 5, 93 / 200), (93 / 200, 99 / 200), (99 / 200, 257 / 500),
    (257 / 500, 53 / 100), (53 / 100, 271 / 500), (271 / 500, 137 / 250),
    (137 / 250, 139 / 250), (139 / 250, 141 / 250), (141 / 250, 143 / 250),
    (143 / 250, 29 / 50), (29 / 50, 147 / 250), (147 / 250, 149 / 250),
    (149 / 250, 151 / 250), (151 / 250, 153 / 250), (153 / 250, 31 / 50),
    (31 / 50, 629 / 1000), (629 / 1000, 637 / 1000), (637 / 1000, 129 / 200),
    (129 / 200, 653 / 1000), (653 / 1000, 661 / 1000), (661 / 1000, 669 / 1000),
    (669 / 1000, 169 / 250), (169 / 250, 687 / 1000), (687 / 1000, 349 / 500),
    (349 / 500, 71 / 100), (71 / 100, 723 / 1000), (723 / 1000, 369 / 500),
    (369 / 500, 189 / 250), (189 / 250, 389 / 500), (389 / 500, 4 / 5),
    (4 / 5, 41 / 50), (41 / 50, 17 / 20), (17 / 20, 9 / 10), (9 / 10, 15 / 16) ]

/-- The slab cover: every slab of `Q9Slabs` is certified. This is the hypothesis under which
the interior assembly of Section 4.11 produces the interior strict inequality. -/
def SlabCover : Prop :=
  ∀ p ∈ Q9Slabs, MonotoneSlabStrict p.1 p.2

/-- The glue that stitches consecutive slabs together: if the strict `q = 9` inequality holds on
`[rLo, rMid]` and on `[rMid, rHi]`, it holds on `[rLo, rHi]`. -/
def SlabTransitivity : Prop :=
  ∀ (rLo rMid rHi : ℝ),
    MonotoneSlabStrict rLo rMid → MonotoneSlabStrict rMid rHi → MonotoneSlabStrict rLo rHi

/-- **The interior strict inequality** (Section 4.11): for every balanced monotone Boolean
non-dictator `g` and every `ρ` in the interior interval `[3/20, 15/16]`,
`E[F_9(T_ρ g)] < F_9(ρ)`. -/
def InteriorStrict : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    SymQStab.Spec.IsBalanced g → SymQStab.Spec.IsBoolean g → IsMonotone g →
    ¬ SymQStab.Spec.IsDictator g → 3 / 20 ≤ ρ → ρ ≤ 15 / 16 →
      SymQStab.Spec.expect (fun x => SymQStab.Spec.F9 (SymQStab.Spec.noiseOp ρ g x)) <
        SymQStab.Spec.F9 ρ

/-- **The exterior strict inequality** (Section 4.8): the strict `q = 9` inequality outside the
interior interval, i.e. for `ρ < 3/20` and for `ρ > 15/16`. -/
def ExteriorStrict : Prop :=
  ∀ (N : ℕ) (g : (Fin N → Bool) → ℝ) (ρ : ℝ),
    SymQStab.Spec.IsBalanced g → SymQStab.Spec.IsBoolean g → IsMonotone g →
    ¬ SymQStab.Spec.IsDictator g → 0 < ρ → ρ < 1 →
      (ρ < 3 / 20 ∨ 15 / 16 < ρ) →
      SymQStab.Spec.expect (fun x => SymQStab.Spec.F9 (SymQStab.Spec.noiseOp ρ g x)) <
        SymQStab.Spec.F9 ρ

end SymQStab.Structure


