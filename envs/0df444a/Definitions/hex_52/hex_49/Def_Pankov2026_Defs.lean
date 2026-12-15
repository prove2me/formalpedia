-- Prove2me | Definitions.hex_52.hex_49.Def_Pankov2026_Defs
-- name    : Pankov2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T22:27:26.68064+00:00
-- url     : https://prove2.me/theorems/524921f3-bf58-5902-9171-59a5680f7e89
-- title:
--   Symmetric designs, binary simplex codes, hyperplanes, the bar map, the codes of Example 9 and the k = 4 construction, central blocks
-- statement:
--   supp and indVec convert between binary vectors and subsets of coordinates; IsSymmetricDesign P B v k l is a symmetric (v, k, lambda) design with 1 < k < v - 1 and lambda > 0; IsSimplexCode k C says C is a subspace of F_2^n, n = 2^k - 1, spanned by k independent rows whose columns are non-zero and distinct; IsHyperplaneOf H C means H <= C with dim H + 1 = dim C; barVec is the map U -> bar U of Section 3 (coordinate i is copied to -i and +i); sZero, sZero' are s_0 = e_{0,1,...,2m-1} and s_0' = e_{0,-1,2,...,2m-1}; rowsS3, rowsS3' are the bases of Example 9; rowsX4, rowsY4, rowsS4, rowsS4', rowsS give X = bar S_3, Y = bar S_3', S_4, S_4' and S = <Y, s_0>; IsPaperDesignK4 B says the blocks of B are the supports of the vectors of (S \ Y) union (X \ {0}); IsLine, IsCentralBlock, dualBlock and IsDualLineTriple are the notions of Section 4. Coordinates of F_2^{4m-1}: label 0 is index 0, -i is index 2i - 1, +i is index 2i.
-- source:
--   M. Pankov, Hadamard designs obtained from binary simplex codes by hyperplane replacement, arXiv:2612.19707 (2026), Sections 2 to 4

import Mathlib

/-!
# Definitions for Pankov, "Hadamard designs obtained from binary simplex codes by
hyperplane replacement"

Source: M. Pankov, arXiv:2612.19707 (2026).

Everything here is a plain definition; no theorems are asserted.

Coordinates. `𝔽₂^n` is `Fin n → ZMod 2`. In `𝔽₂^7` the paper's coordinate `i ∈ {1, …, 7}`
is the index `i - 1`. In `𝔽₂^{4m-1}` the paper writes vectors as
`(x₀, x₋₁, x₁, …, x₋₍₂ₘ₋₁₎, x₂ₘ₋₁)`; the paper's label `0` is index `0`, label `-i` is index
`2i - 1` and label `+i` is index `2i`.
-/

set_option autoImplicit false

namespace Pankov2026

/-- The support of a binary vector. -/
def supp {n : ℕ} (x : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ 0)

/-- The incidence vector `e_B` of a subset `B` of the coordinates. -/
def indVec {n : ℕ} (b : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun i => if i ∈ b then 1 else 0

/-- The vector of `𝔽₂^n` whose support is the set of indices listed in `l`. -/
def vecOfList (n : ℕ) (l : List ℕ) : Fin n → ZMod 2 :=
  fun i => if i.val ∈ l then 1 else 0

/-- A symmetric `(v, k, λ)`-design on the point set `P` with block family `B`
(conditions (1) to (3) of Section 2, together with `1 < k < v - 1` and `λ > 0`). -/
def IsSymmetricDesign {α : Type*} [DecidableEq α] (P : Finset α) (B : Finset (Finset α))
    (v k l : ℕ) : Prop :=
  1 < k ∧ k < v - 1 ∧ 0 < l ∧ P.card = v ∧ B.card = v ∧
  (∀ b ∈ B, b ⊆ P ∧ b.card = k) ∧
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (B.filter (fun b => p ∈ b ∧ q ∈ b)).card = l

/-- A binary simplex code of dimension `k` (Huffman and Pless, Section 1.8): a subspace of
`𝔽₂^n` with `n = 2^k - 1` having a basis whose `k × n` matrix has non-zero, mutually distinct
columns. `M i` is the `i`-th row. -/
def IsSimplexCode {n : ℕ} (k : ℕ) (C : Submodule (ZMod 2) (Fin n → ZMod 2)) : Prop :=
  n = 2 ^ k - 1 ∧ ∃ M : Fin k → (Fin n → ZMod 2),
    LinearIndependent (ZMod 2) M ∧ C = Submodule.span (ZMod 2) (Set.range M) ∧
    (∀ j, (fun i => M i j) ≠ 0) ∧ Function.Injective (fun j => fun i => M i j)

/-- `H` is a hyperplane of the (finite-dimensional) subspace `C`. -/
def IsHyperplaneOf {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (H C : Submodule (ZMod 2) V) : Prop :=
  H ≤ C ∧ Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) C

/-- The span of the rows `M i`. -/
noncomputable def rowSpan {r n : ℕ} (M : Fin r → (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range M)

/-- The map `U ↦ Ū` of Section 3 on vectors: `e_{i₁,…,i_t} ↦ e_{±i₁,…,±i_t}`, from
`𝔽₂^n` to `𝔽₂^N` (used with `n = 2m - 1`, `N = 4m - 1`): index `0` gets `0`; indices
`2i - 1` and `2i` get the value of coordinate `i`, which is index `i - 1`. -/
def barVec {n N : ℕ} (x : Fin n → ZMod 2) : Fin N → ZMod 2 :=
  fun j => if h : j.val = 0 ∨ n ≤ (j.val + 1) / 2 - 1 then 0
    else x ⟨(j.val + 1) / 2 - 1, by omega⟩

/-- `s₀ = e_{0, 1, …, 2m-1}` in `𝔽₂^N`, `N = 4m - 1`: index `0` and all indices `2i` (labels `+i`). -/
def sZero (N : ℕ) : Fin N → ZMod 2 :=
  fun j => if j.val % 2 = 0 then 1 else 0

/-- `s₀' = e_{0, -1, 2, …, 2m-1}` in `𝔽₂^N`, `N = 4m - 1`: indices `0`, `1` and all `2i` with `i ≥ 2`. -/
def sZero' (N : ℕ) : Fin N → ZMod 2 :=
  fun j => if j.val = 1 ∨ (j.val % 2 = 0 ∧ j.val ≠ 2) then 1 else 0

/-- Example 9: the basis `x₁ = e_{1,2,3,4}, x₂ = e_{3,4,5,6}, x₃ = e_{2,3,6,7}` of `S₃`. -/
def rowsS3 : Fin 3 → (Fin 7 → ZMod 2) :=
  ![vecOfList 7 [0, 1, 2, 3], vecOfList 7 [2, 3, 4, 5], vecOfList 7 [1, 2, 5, 6]]

/-- Example 9: the basis `y₁ = e_{1,2,6,7}, y₂ = e_{1,2,3,5}, y₃ = e_{2,4,5,6}` of `S₃'`. -/
def rowsS3' : Fin 3 → (Fin 7 → ZMod 2) :=
  ![vecOfList 7 [0, 1, 5, 6], vecOfList 7 [0, 1, 2, 4], vecOfList 7 [1, 3, 4, 5]]

/-- `X = S̄₃` for `m = 2`: the rows `x̄₁, x̄₂, x̄₃` in `𝔽₂^{15}`. -/
def rowsX4 : Fin 3 → (Fin 15 → ZMod 2) := fun i => barVec (rowsS3 i)

/-- `Y = S̄₃'` for `m = 2`: the rows `ȳ₁, ȳ₂, ȳ₃` in `𝔽₂^{15}`. -/
def rowsY4 : Fin 3 → (Fin 15 → ZMod 2) := fun i => barVec (rowsS3' i)

/-- Proposition 1 (proof) for `m = 2`: `S₄ = ⟨S̄₃, s₀⟩`. -/
def rowsS4 : Fin 4 → (Fin 15 → ZMod 2) :=
  ![rowsX4 0, rowsX4 1, rowsX4 2, sZero 15]

/-- Proposition 1 (proof) for `m = 2`: `S₄' = ⟨S̄₃', s₀'⟩`. -/
def rowsS4' : Fin 4 → (Fin 15 → ZMod 2) :=
  ![rowsY4 0, rowsY4 1, rowsY4 2, sZero' 15]

/-- Proof of Theorem 1 for `k = 4`: `S = ⟨Y, s₀⟩` with `Y = S̄₃'`. -/
def rowsS : Fin 4 → (Fin 15 → ZMod 2) :=
  ![rowsY4 0, rowsY4 1, rowsY4 2, sZero 15]

/-- The block family of the design `𝒟` of Theorem 1 for `k = 4` (Sections 3 and 4):
`X = S̄₃`, `Y = S̄₃'`, `S = ⟨Y, s₀⟩`; the blocks are the supports of the vectors of
`(S \ Y) ∪ (X \ {0})`. -/
def IsPaperDesignK4 (B : Finset (Finset (Fin 15))) : Prop :=
  ∀ b, b ∈ B ↔ ∃ x ∈ ((rowSpan rowsS : Set (Fin 15 → ZMod 2)) \
      (rowSpan rowsY4 : Set (Fin 15 → ZMod 2))) ∪
      ((rowSpan rowsX4 : Set (Fin 15 → ZMod 2)) \ {0}),
    supp x = b

/-- `b`, `b'`, `b''` form a line: `b'' = b △ b'` (Section 4). -/
def IsLine {α : Type*} [DecidableEq α] (b b' b'' : Finset α) : Prop :=
  b'' = symmDiff b b'

/-- A central block (Section 4): every other block lies on a line with it. -/
def IsCentralBlock {α : Type*} [DecidableEq α] (B : Finset (Finset α)) (b : Finset α) : Prop :=
  b ∈ B ∧ ∀ b' ∈ B, b' ≠ b → ∃ b'' ∈ B, IsLine b b' b''

/-- The block `𝓑_p` of the dual design: all blocks containing the point `p`. -/
def dualBlock {α : Type*} [DecidableEq α] (B : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  B.filter (fun b => p ∈ b)

/-- The lines of the projective space `𝒫` built from a block family on `Fin 7`
(Section 4): three distinct points contained in no block. -/
def IsDualLineTriple {n : ℕ} (B : Finset (Finset (Fin n))) (i j t : Fin n) : Prop :=
  i ≠ j ∧ i ≠ t ∧ j ≠ t ∧ ∀ b ∈ B, ¬ (i ∈ b ∧ j ∈ b ∧ t ∈ b)

end Pankov2026


