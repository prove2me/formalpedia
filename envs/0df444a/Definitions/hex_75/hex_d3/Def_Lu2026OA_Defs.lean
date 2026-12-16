-- Prove2me | Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
-- name    : Lu2026OA_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:13:07.748038+00:00
-- url     : https://prove2.me/theorems/75d3e5c2-6c89-5d4c-b9a8-f737e6a8543a
-- title:
--   Orthogonal arrays, difference matrices with adders, admissible sets and Construction 3.4
-- statement:
--   IsOA t k A: for every injective choice of t columns of the array A, the map sending a row to its entries in those columns is a bijection onto all t-tuples (index 1). HasOA t k v: an OA with v^t rows, k columns and v symbols exists. IsResolution A cls: for each class c, column and symbol x exactly one row of class c has x in that column; HasResolvableOA k v: an OA(3, k, v) with a resolution into v^2 classes exists. IsDiffMatrix k D: for distinct rows h, l the differences D h j - D l j list every group element exactly once. withAdder D w adds w j to rows 3 and 4; IsAdder D w: w is a bijection and withAdder D w is again a difference matrix. HasDMAdder G: a four-row difference matrix with an adder, columns indexed by G, exists. form e q: the eleven expressions x0, x1, x2, z +- x0 +- x1 +- x2 of a quadruple q = (x0, x1, x2; z). IsAdmissible L: each expression takes every value exactly once on L. colOf q = (x0, -x0, z - x2 - x1, z - x2 + x1) and adderOf q = 2 x2 (equation 3.1). arrayOf D w: the array of Lemma 2.1. rho, sigma, mkQ, closeRS, Pset, Lset, Cquad, Hset and lam: the maps, sets and unit lambda of Construction 3.4 over Z_{3s}.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Sections 1 to 3

import Mathlib

/-!
# Definitions for X.-N. Lu (2026), "Orthogonal arrays OA(3,6,v) exist for all odd v ≥ 5"

arXiv:2612.20554. Orthogonal arrays of index one, difference matrices with adders over finite
abelian groups, admissible sets of quadruples, and the explicit construction over `ZMod (3 * s)`.
-/

set_option autoImplicit false

namespace Lu2026OA

/-- `A` is an orthogonal array `OA(t, k)` of index one with rows `R` and symbols `α`: for every
choice of `t` distinct columns (in any order), every ordered `t`-tuple of symbols occurs in exactly
one row. -/
def IsOA {R α : Type*} (t k : ℕ) (A : R → Fin k → α) : Prop :=
  ∀ c : Fin t → Fin k, Function.Injective c → Function.Bijective fun r i => A r (c i)

/-- An `OA(t, k, v)` exists: a `v^t × k` array over `v` symbols. -/
def HasOA (t k v : ℕ) : Prop :=
  ∃ A : Fin (v ^ t) → Fin k → Fin v, IsOA t k A

/-- `cls` resolves `A` into classes that are each an `OA(1, k)`: in every class and every column,
every symbol occurs exactly once. -/
def IsResolution {R C α : Type*} {k : ℕ} (A : R → Fin k → α) (cls : R → C) : Prop :=
  ∀ c : C, ∀ col : Fin k, ∀ x : α, ∃! r : R, cls r = c ∧ A r col = x

/-- A resolvable `OA(3, k, v)` exists: an `OA(3, k, v)` whose rows split into `v^2` classes, each an
`OA(1, k, v)`. -/
def HasResolvableOA (k v : ℕ) : Prop :=
  ∃ A : Fin (v ^ 3) → Fin k → Fin v, IsOA 3 k A ∧
    ∃ cls : Fin (v ^ 3) → Fin (v ^ 2), IsResolution A cls

/-- A `(G, k, 1)`-difference matrix with column set `J`: for any two distinct rows `h, l`, the
differences `D h j - D l j` list every element of `G` exactly once. -/
def IsDiffMatrix {G J : Type*} [AddCommGroup G] (k : ℕ) (D : Fin k → J → G) : Prop :=
  ∀ h l : Fin k, h ≠ l → Function.Bijective fun j => D h j - D l j

/-- The matrix `D^w`: rows 1 and 2 unchanged, `w j` added to rows 3 and 4 (indices 2 and 3). -/
def withAdder {G J : Type*} [AddCommGroup G] (D : Fin 4 → J → G) (w : J → G) : Fin 4 → J → G :=
  fun i j => if (i : ℕ) < 2 then D i j else D i j + w j

/-- `w` is an adder for the four-row difference matrix `D`: `w` lists every element of `G` once
and `D^w` is again a difference matrix. -/
def IsAdder {G J : Type*} [AddCommGroup G] (D : Fin 4 → J → G) (w : J → G) : Prop :=
  Function.Bijective w ∧ IsDiffMatrix 4 (withAdder D w)

/-- `G` admits a `(G, 4, 1)`-difference matrix with an adder (columns indexed by `G`, so there
are `|G|` of them). -/
def HasDMAdder (G : Type*) [AddCommGroup G] : Prop :=
  ∃ D : Fin 4 → G → G, ∃ w : G → G, IsDiffMatrix 4 D ∧ IsAdder D w

/-- A quadruple `(x₀, x₁, x₂; z)`. -/
abbrev Quad (G : Type*) := G × G × G × G

/-- The eleven expressions `x₀, x₁, x₂, z ± x₀ ± x₁ ± x₂` of Definition 3.2. -/
def form {G : Type*} [AddCommGroup G] (e : Fin 11) (q : Quad G) : G :=
  let x₀ := q.1; let x₁ := q.2.1; let x₂ := q.2.2.1; let z := q.2.2.2
  ![x₀, x₁, x₂, z + x₀ + x₁ + x₂, z + x₀ + x₁ - x₂, z + x₀ - x₁ + x₂, z + x₀ - x₁ - x₂,
    z - x₀ + x₁ + x₂, z - x₀ + x₁ - x₂, z - x₀ - x₁ + x₂, z - x₀ - x₁ - x₂] e

/-- Definition 3.2: `L` is admissible if each of the eleven expressions takes every value of `G`
exactly once on `L` (so `L` has exactly `|G|` quadruples). -/
def IsAdmissible {G : Type*} [AddCommGroup G] (L : Finset (Quad G)) : Prop :=
  ∀ e : Fin 11, ∀ y : G, ∃! q, q ∈ L ∧ form e q = y

/-- Equation (3.1): the column `(x₀, -x₀, z - x₂ - x₁, z - x₂ + x₁)` of a quadruple. -/
def colOf {G : Type*} [AddCommGroup G] (q : Quad G) : Fin 4 → G :=
  ![q.1, -q.1, q.2.2.2 - q.2.2.1 - q.2.1, q.2.2.2 - q.2.2.1 + q.2.1]

/-- The adder entry `e = 2 x₂` of a quadruple. -/
def adderOf {G : Type*} [AddCommGroup G] (q : Quad G) : G := q.2.2.1 + q.2.2.1

/-- The array of Lemma 2.1: the row indexed by `(j, a, b)` is
`(a - d₁ⱼ, a - d₂ⱼ, b + d₃ⱼ, b + d₄ⱼ, -a - b, -a - b + wⱼ)`. -/
def arrayOf {G J : Type*} [AddCommGroup G] (D : Fin 4 → J → G) (w : J → G) :
    J × G × G → Fin 6 → G :=
  fun r => ![r.2.1 - D 0 r.1, r.2.1 - D 1 r.1, r.2.2 + D 2 r.1, r.2.2 + D 3 r.1,
    -r.2.1 - r.2.2, -r.2.1 - r.2.2 + w r.1]

/-- The map `ρ (x₀, x₁, x₂; z) = (x₁, x₂, x₀; z + s)` over `ZMod (3 s)`. -/
def rho (s : ℕ) (q : Quad (ZMod (3 * s))) : Quad (ZMod (3 * s)) :=
  (q.2.1, q.2.2.1, q.1, q.2.2.2 + (s : ZMod (3 * s)))

/-- The map `σ (x₀, x₁, x₂; z) = (-x₀, -x₂, -x₁; -z)`. -/
def sigma (s : ℕ) (q : Quad (ZMod (3 * s))) : Quad (ZMod (3 * s)) :=
  (-q.1, -q.2.2.1, -q.2.1, -q.2.2.2)

/-- A quadruple with integer entries, read in `ZMod (3 s)`. -/
def mkQ (s : ℕ) (a b c d : ℤ) : Quad (ZMod (3 * s)) :=
  ((a : ZMod (3 * s)), (b : ZMod (3 * s)), (c : ZMod (3 * s)), (d : ZMod (3 * s)))

/-- `⟨ρ⟩⟨σ⟩ P`: close a set of quadruples under `σ`, then under `ρ`. -/
def closeRS (s : ℕ) (P : Finset (Quad (ZMod (3 * s)))) : Finset (Quad (ZMod (3 * s))) :=
  let S := P ∪ P.image (sigma s)
  S ∪ S.image (rho s) ∪ S.image (fun q => rho s (rho s q))

/-- The base set `𝒫` of Construction 3.4, with `s = 2m + 1`. -/
def Pset (s : ℕ) : Finset (Quad (ZMod (3 * s))) :=
  let mN : ℕ := (s - 1) / 2
  let m : ℤ := mN
  if s % 6 = 1 then
    ((Finset.Icc 2 mN).image fun jN : ℕ =>
        let j : ℤ := jN
        mkQ s j (j + m) (j + 2 * m) (s * j)) ∪
      {mkQ s 1 (-3 * m - 1) (-2 * m - 1) (2 * m + 1), mkQ s 0 (m + 1) (-m - 1) 0}
  else
    ((Finset.Icc 1 (mN - 2)).image fun jN : ℕ =>
        let j : ℤ := jN
        mkQ s j (j - 2 * m - 2) (j + 2 * m + 2) (-(s : ℤ) * j)) ∪
      {mkQ s (-m - 3) m (-m - 2) 0, mkQ s (-3 * m - 1) (1 - m) (-m - 1) (2 * m + 1),
        mkQ s 0 (-2 * m - 2) (2 * m + 2) 0}

/-- The set `ℒ = ⟨ρ⟩⟨σ⟩ 𝒫` of Construction 3.4. -/
def Lset (s : ℕ) : Finset (Quad (ZMod (3 * s))) := closeRS s (Pset s)

/-- The quadruple `C` of Construction 3.4 (fixed by `σ`). -/
def Cquad (s : ℕ) : Quad (ZMod (3 * s)) :=
  let m : ℤ := (((s - 1) / 2 : ℕ) : ℤ)
  if s % 6 = 1 then mkQ s 0 (m + 1) (-m - 1) 0 else mkQ s 0 (-2 * m - 2) (2 * m + 2) 0

/-- The set `ℋ = {ρ C} ∪ {ρ^i P : P ∈ 𝒫 \ {C}, i = 0, 1, 2}`. -/
def Hset (s : ℕ) : Finset (Quad (ZMod (3 * s))) :=
  let P' := (Pset s).erase (Cquad s)
  {rho s (Cquad s)} ∪ P' ∪ P'.image (rho s) ∪ P'.image (fun q => rho s (rho s q))

/-- The unit `λ = 1 + s` if `s ≡ 1 (mod 6)` and `λ = 1 - s` if `s ≡ 5 (mod 6)`. -/
def lam (s : ℕ) : ZMod (3 * s) := if s % 6 = 1 then 1 + (s : ZMod (3 * s)) else 1 - (s : ZMod (3 * s))

end Lu2026OA


