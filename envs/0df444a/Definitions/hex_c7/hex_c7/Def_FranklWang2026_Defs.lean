-- Prove2me | Definitions.hex_c7.hex_c7.Def_FranklWang2026_Defs
-- name    : FranklWang2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T07:50:25.204061+00:00
-- url     : https://prove2.me/theorems/c7c7e3e9-ae4f-53a0-b343-dcf7fb8ba058
-- title:
--   Definitions: r-wise union families, minimum degree, holes, traces, cross-union pairs, Fourier coefficients on the cube, and the two cited theorems
-- statement:
--   Families of subsets of a finite ground set of size n: r-wise union (no at most r members cover the ground set), covering, downset, link F(x), degree and minimum degree, the Brace and Daykin family B_Z = {B : |B cap Z| <= 1}, holes, traces F|_Y, cross-union pairs on X, Walsh characters and Fourier coefficients of the indicator of F, density |F|/2^n, and the cited results Theorem 2.1 (Frankl 1991) and Theorem 1.3(ii) for r = 4 (Frankl 2019) stated as propositions to be used only as hypotheses.
-- source:
--   P. Frankl and J. Wang, The Minimum Degree of Four-wise Union Families, arXiv:2612.09658v1 (2026), Sections 1 to 3

import Mathlib

/-!
# Frankl and Wang (2026): the minimum degree of four-wise union families

Definitions for P. Frankl and J. Wang, *The Minimum Degree of Four-wise Union Families*,
arXiv:2612.09658v1 (2026). The ground set is a finite type `α` with `n = Fintype.card α`
elements; a family is a `Finset (Finset α)`.
-/

namespace FranklWang2026

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `F` is `r`-wise union: no choice of at most `r` members of `F` (equivalently, of `r`
members with repetition allowed, `r ≥ 1`) has union equal to the whole ground set. -/
def IsRUnion (r : ℕ) (F : Finset (Finset α)) : Prop :=
  ∀ s : Finset (Finset α), s ⊆ F → s.Nonempty → s.card ≤ r → s.sup id ≠ univ

/-- `F` is covering: every element of the ground set lies in some member of `F`. -/
def IsCovering (F : Finset (Finset α)) : Prop :=
  ∀ x : α, ∃ A ∈ F, x ∈ A

/-- `F` is a downset (a complex): it is closed under taking subsets. -/
def IsDownset (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B, B ⊆ A → B ∈ F

/-- The link `F(x) = {F \ {x} : x ∈ F ∈ F}`. -/
def link (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (F.filter (fun A => x ∈ A)).image (fun A => A.erase x)

/-- The degree of `x`: the number of members of `F` containing `x` (this equals `|F(x)|`). -/
def deg (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun A => x ∈ A)).card

/-- The minimum degree `δ(F) = min_x |F(x)|` (equal to `0` when the ground set is empty). -/
noncomputable def minDeg (F : Finset (Finset α)) : ℕ :=
  ⨅ x : α, deg F x

/-- The Brace and Daykin family `B_Z = {B : |B ∩ Z| ≤ 1}`. -/
def braceDaykin (Z : Finset α) : Finset (Finset α) :=
  univ.filter (fun B => (B ∩ Z).card ≤ 1)

/-- `H` is a hole of `F`: `H ≠ ∅` and every member of `F` meets `H` in at most one element. -/
def IsHole (F : Finset (Finset α)) (H : Finset α) : Prop :=
  H.Nonempty ∧ ∀ A ∈ F, (A ∩ H).card ≤ 1

/-- The trace `F|_Y = {F ∩ Y : F ∈ F}`. -/
def trace (F : Finset (Finset α)) (Y : Finset α) : Finset (Finset α) :=
  F.image (fun A => A ∩ Y)

/-- Families `G, H` of subsets of the ground set `X` are cross-union (cross 1-union) on `X`:
`G ∪ H ≠ X` for all `G ∈ G`, `H ∈ H`. -/
def IsCrossUnionOn (X : Finset α) (G H : Finset (Finset α)) : Prop :=
  ∀ A ∈ G, ∀ B ∈ H, A ∪ B ≠ X

/-- The Walsh character `χ_S(A) = (-1)^{|S ∩ A|}`. -/
def walsh (S A : Finset α) : ℝ :=
  (-1) ^ (S ∩ A).card

/-- The Fourier coefficient `f̂(S) = 2^{-n} ∑_{A ∈ F} χ_S(A)` of the indicator of `F`. -/
noncomputable def fourier (F : Finset (Finset α)) (S : Finset α) : ℝ :=
  (∑ A ∈ F, walsh S A) / 2 ^ Fintype.card α

/-- The density `α = 2^{-n} |F|`. -/
noncomputable def density (F : Finset (Finset α)) : ℝ :=
  (F.card : ℝ) / 2 ^ Fintype.card α

/-- **Theorem 2.1** of the paper (Frankl 1991), cited there and not proved in it, stated on a
ground set `Y ⊆ α`: if `F₁, F₂, F₃ ⊆ 2^Y` are cross 2-union (`|F₁ ∪ F₂ ∪ F₃| ≤ |Y| - 2`) then
`|F₁| |F₂| |F₃| ≤ 2^{3(|Y| - 2)}`. Used only as a hypothesis. -/
def CitedThm21 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (Y : Finset α) (F₁ F₂ F₃ : Finset (Finset α)),
    (∀ A ∈ F₁, A ⊆ Y) → (∀ A ∈ F₂, A ⊆ Y) → (∀ A ∈ F₃, A ⊆ Y) →
    (∀ A ∈ F₁, ∀ B ∈ F₂, ∀ C ∈ F₃, (A ∪ B ∪ C).card + 2 ≤ Y.card) →
    (F₁.card : ℝ) * F₂.card * F₃.card ≤ (2 : ℝ) ^ (3 * ((Y.card : ℤ) - 2))

/-- **Theorem 1.3(ii)** of the paper (Frankl 2019) for `r = 4`, cited there and not proved in it:
a covering `4`-wise union family with `|F₁ ∪ F₂ ∪ F₃| ≤ n - 3` for all members has
`|F| ≤ 7 · 2^{n-6}`. Used only as a hypothesis. -/
def CitedThm13ii (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ F : Finset (Finset α), IsCovering F → IsRUnion 4 F →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, (A ∪ B ∪ C).card + 3 ≤ Fintype.card α) →
    (F.card : ℝ) ≤ 7 * (2 : ℝ) ^ ((Fintype.card α : ℤ) - 6)

end FranklWang2026


