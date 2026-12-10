-- Prove2me | Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
-- name    : ConantFreitagMubayiTerry2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:29:40.626267+00:00
-- url     : https://prove2.me/theorems/305e8cf4-6f9c-5536-95b9-55b7bc07c4db
-- title:
--   Erdős-Evans-Welsh: partial, affine and projective planes, embeddings, presemifields and the Kantor-Williams multiplication
-- statement:
--   An incidence structure is a type of points with a set of lines (sets of points). Partial plane: two distinct lines meet in at most one point. Affine plane: partial plane with joins, unique parallels and three non-collinear points. Projective plane: partial plane in which distinct lines meet, with joins and four points no three collinear. Embedding: injective maps on points and lines preserving incidence; strong embedding also reflects it. Rich partial plane: at least two points, every line has two points, every two points are joined. The incidence set I(P,L). The lines x = c and y = x * m + b of the plane coordinatized by a binary operation. A presemifield multiplication on a field: biadditive with no zero divisors. The Kantor-Williams multiplication x * y = x y^2 + sum_i (y Tr_i(w_i x) + w_i Tr_i(x y)).
-- source:
--   G. Conant, J. Freitag, D. Mubayi and C. Terry, A solution to the Erdős-Evans-Welsh problem, arXiv:2612.09330v1 (2026), Section 2 (Definitions 2.1, 2.2, 2.4, 2.7 / def:KWm, Remark rem:strong) and Section 3 (rich partial planes, I(P,L))

import Mathlib

/-!
# Definitions for Conant, Freitag, Mubayi and Terry (2026), the Erdős-Evans-Welsh problem

G. Conant, J. Freitag, D. Mubayi and C. Terry, "A solution to the Erdős-Evans-Welsh problem",
arXiv:2612.09330.

An incidence structure is a type `P` of points together with a set `L` of subsets of `P`, the
lines (Section 2.1 of the paper).
-/

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

variable {P P' : Type*}

/-- A partial plane: any two distinct lines meet in at most one point. -/
def IsPartialPlane (L : Set (Set P)) : Prop :=
  ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → (l₁ ∩ l₂).Subsingleton

/-- Three points are collinear if some line contains all three. -/
def Collinear3 (L : Set (Set P)) (p q r : P) : Prop :=
  ∃ l ∈ L, p ∈ l ∧ q ∈ l ∧ r ∈ l

/-- Every two distinct points are contained in a line. -/
def HasJoins (L : Set (Set P)) : Prop :=
  ∀ p q : P, p ≠ q → ∃ l ∈ L, p ∈ l ∧ q ∈ l

/-- An affine plane (Definition 2.1 (1)): a partial plane in which every two distinct points
lie on a line, every line `l` and point `p ∉ l` admit exactly one line through `p` disjoint
from `l`, and there are three non-collinear points. -/
def IsAffinePlane (L : Set (Set P)) : Prop :=
  IsPartialPlane L ∧ HasJoins L ∧
    (∀ l ∈ L, ∀ p, p ∉ l → ∃! l', l' ∈ L ∧ p ∈ l' ∧ Disjoint l l') ∧
    ∃ p q r : P, ¬ Collinear3 L p q r

/-- A projective plane (Definition 2.1 (2)): a partial plane in which every two distinct lines
meet, every two distinct points lie on a line, and there are four distinct points no three of
which are collinear. -/
def IsProjectivePlane (L : Set (Set P)) : Prop :=
  IsPartialPlane L ∧ (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → (l₁ ∩ l₂).Nonempty) ∧ HasJoins L ∧
    ∃ a b c d : P, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      ¬ Collinear3 L a b c ∧ ¬ Collinear3 L a b d ∧ ¬ Collinear3 L a c d ∧
      ¬ Collinear3 L b c d

/-- An embedding of `(P, L)` in `(P', L')` (Definition 2.2): injective maps on points and on
lines such that `p ∈ ℓ` implies `Φ(p) ∈ Φ(ℓ)`. -/
def IsEmbedding (L : Set (Set P)) (L' : Set (Set P')) (f : P → P') (g : L → L') : Prop :=
  Function.Injective f ∧ Function.Injective g ∧ ∀ (p : P) (l : L), p ∈ (l : Set P) →
    f p ∈ (g l : Set P')

/-- `(P, L)` embeds in `(P', L')`. -/
def Embeds (L : Set (Set P)) (L' : Set (Set P')) : Prop :=
  ∃ (f : P → P') (g : L → L'), IsEmbedding L L' f g

/-- A strong embedding (Remark 2.3): additionally `Φ(p) ∈ Φ(ℓ)` implies `p ∈ ℓ`. -/
def IsStrongEmbedding (L : Set (Set P)) (L' : Set (Set P')) (f : P → P') (g : L → L') : Prop :=
  IsEmbedding L L' f g ∧ ∀ (p : P) (l : L), f p ∈ (g l : Set P') → p ∈ (l : Set P)

/-- A rich partial plane (Section 3): at least two points, every line has at least two points,
and every two distinct points lie on a line. -/
def IsRich (L : Set (Set P)) : Prop :=
  IsPartialPlane L ∧ 2 ≤ Nat.card P ∧ (∀ l ∈ L, ∃ p q, p ≠ q ∧ p ∈ l ∧ q ∈ l) ∧ HasJoins L

/-- The incidence set `I(P, L) = {(p, ℓ) : p ∈ ℓ}`. -/
def Incidences (L : Set (Set P)) : Set (P × L) :=
  {x | x.1 ∈ (x.2 : Set P)}

/-- The lines of the affine plane coordinatized by a binary operation `⋆` on `F`
(Definition 2.4): the vertical lines `x = c` and the lines `y = x ⋆ m + b`. -/
def affineLines (F : Type*) [Add F] (mul : F → F → F) : Set (Set (F × F)) :=
  {l | (∃ c : F, l = {z | z.1 = c}) ∨ ∃ m b : F, l = {z | z.2 = mul z.1 m + b}}

/-- A finite presemifield multiplication on the additive group of a field `F` (Section 2.2):
biadditive, with no zero divisors. On a finite `F` this makes `(F^×, ⋆)` a quasigroup. -/
def IsPresemifieldMul {F : Type*} [Field F] (mul : F → F → F) : Prop :=
  (∀ x x' y, mul (x + x') y = mul x y + mul x' y) ∧
    (∀ x y y', mul x (y + y') = mul x y + mul x y') ∧
    ∀ x y, mul x y = 0 → x = 0 ∨ y = 0

/-- The Kantor-Williams multiplication (Definition 2.7) for subfields `K₁, ..., K_t` of `F` and
parameters `ω₁, ..., ω_t`:
`x ⋆ y = x y² + ∑ᵢ (y Trᵢ(ωᵢ x) + ωᵢ Trᵢ(x y))`, with `Trᵢ = Tr_{F/Kᵢ}`. -/
noncomputable def kwMul {F : Type*} [Field F] {t : ℕ} (K : Fin t → Subfield F) (ω : Fin t → F)
    (x y : F) : F :=
  x * y ^ 2 + ∑ i, (y * (Algebra.trace (K i) F (ω i * x) : F) +
    ω i * (Algebra.trace (K i) F (x * y) : F))

end ConantFreitagMubayiTerry2026


