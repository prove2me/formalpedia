-- Prove2me | Definitions.hex_9e.hex_8a.Def_QROMSuccinctQMA_Basic
-- name    : QROMSuccinctQMA_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:08.575061+00:00
-- url     : https://prove2.me/theorems/9e8a2928-476d-5e97-b633-9c019f98ee58
-- title:
--   Section 2.1 conventions: registers as finite bases, norms, operator norm, commutators, effects, Hadamard, CNOT, SWAP, U_RO
-- statement:
--   Conventions for the whole mission (Section 2.1). A register is a finite-dimensional complex Hilbert space with a computational basis `G`; vectors are `G → ℂ`, operators are matrices `Matrix G G ℂ` acting on column vectors, several registers form the product basis (the tensor product, `A ⊗ₖ B`). `Bits n = Fin n → Bool` is the basis of `n` qubits.
--   - `vnorm v` is the ℓ₂ norm; `opNorm A` the operator norm (the norm of `A` as a continuous linear map on ℓ₂(G)); `comm A B = AB − BA`.
--   - `expect Λ v = ⟨v|Λ|v⟩`; `IsEffect Λ` means `0 ≤ Λ ≤ I` (the acceptance operator of an unbounded distinguisher); `IsUnitary`, `IsProj`.
--   - `hadamard n`: ⟨x|H^{⊗n}|y⟩ = 2^{−n/2}(−1)^{⟨x,y⟩}; `cnotBits n`: |a,b⟩ ↦ |a, b⊕a⟩; `swapOp`; `roUnitary f`: |x⟩|y⟩ ↦ |x⟩|y⊕f(x)⟩; `avgRO X m F`: the average of F over all functions X → {0,1}^m (RO ← U(m) on the finite query domain X).
--   - `bitsVal` orders {0,1}^n by binary value (used for "the first preimage" in Eq. (4)).
-- source:
--   Chiesa and Hu, Succinct Arguments for QMA in the Quantum Random Oracle Model, arXiv:2609.37429v2, Section 2.1, pp. 6-7, and Section 2.3, p. 8

import Mathlib

set_option autoImplicit false

open scoped Kronecker Matrix ComplexOrder

/-!
# Basic linear-algebra conventions (Section 2.1)

Chiesa and Hu, *Succinct Arguments for QMA in the Quantum Random Oracle Model*,
arXiv:2609.37429v2, Section 2.1 (pp. 6-7).

Conventions used throughout the mission.

* A register is a finite-dimensional complex Hilbert space with a named computational basis: a
  register with basis `G` (a `Fintype`) is `G → ℂ`. Several registers side by side form the
  product basis `G × H` (the tensor product), so `A ⊗ₖ B` (`Matrix.kronecker`) is `A ⊗ B`.
* `n` qubits have basis `Bits n = Fin n → Bool` (bit `i` of the string is qubit `i`).
* A (subnormalized) state is a vector `v : G → ℂ` (of norm `≤ 1`); `vnorm v` is its `ℓ₂` norm.
* An operator is a square matrix `Matrix G G ℂ` acting on column vectors (`A *ᵥ v`); `opNorm A`
  is the operator norm `max_{‖v‖ = 1} ‖A v‖` (the norm of `A` as a continuous linear map on the
  Euclidean space `ℓ₂(G)`).
* `[A, B] = AB − BA`.
* A distinguisher's acceptance is a POVM effect `0 ≤ Λ ≤ I` (`IsEffect`); a computationally
  unbounded distinguisher acting on a state `v` outputs `1` with probability `⟨v|Λ|v⟩`
  (`expect Λ v`). For a subnormalized `v` (the branch of a game in which all earlier checks
  passed) this is the probability that the game reaches the distinguisher *and* it outputs `1`.
-/

namespace QROMSuccinctQMA

/-- `n`-bit strings: the computational basis of `n` qubits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

/-- The all-zero string `0^n`. -/
def zeros (n : ℕ) : Bits n := fun _ => false

/-- Bitwise XOR `x ⊕ y`. -/
def bxor {n : ℕ} (x y : Bits n) : Bits n := fun i => xor (x i) (y i)

/-- The inner product `⟨x, y⟩` of bit strings, as the number of positions where both are `1`
(only its parity is used). -/
def bdot {n : ℕ} (x y : Bits n) : ℕ := (Finset.univ.filter fun i => x i && y i).card

/-- The binary value `Σ_i x_i 2^i` of a bit string (used to order `{0,1}^n`). -/
def bitsVal {n : ℕ} (x : Bits n) : ℕ := ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

noncomputable section

variable {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

/-- The `ℓ₂` norm `‖|v⟩‖ = √⟨v|v⟩` of a vector. -/
def vnorm (v : G → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ G)‖

/-- The operator norm `‖A‖ = max_{‖v‖=1} ‖A v‖`. -/
def opNorm (A : Matrix G G ℂ) : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G) A‖

/-- The commutator `[A, B] = AB − BA`. -/
def comm (A B : Matrix G G ℂ) : Matrix G G ℂ := A * B - B * A

/-- The basis vector `|g⟩`. -/
def ket (g : G) : G → ℂ := Pi.single g 1

/-- The linear map sending `|g⟩ ↦ |f g⟩` (a permutation matrix when `f` is a bijection). -/
def basisMap (f : G → H) : Matrix H G ℂ := Matrix.of fun h g => if h = f g then 1 else 0

/-- `⟨v|Λ|v⟩`, the acceptance probability of the effect `Λ` on the (subnormalized) state `v`. -/
def expect (Λ : Matrix G G ℂ) (v : G → ℂ) : ℝ := RCLike.re (star v ⬝ᵥ (Λ *ᵥ v))

/-- A POVM effect `0 ≤ Λ ≤ I`: the acceptance operator of a computationally unbounded quantum
distinguisher (any quantum algorithm with a one-bit output, after Naimark dilation and deferred
measurement, accepts a state `v` with probability `⟨v|Λ|v⟩` for such a `Λ`). -/
def IsEffect (Λ : Matrix G G ℂ) : Prop := Λ.PosSemidef ∧ (1 - Λ).PosSemidef

/-- `U` is unitary. -/
def IsUnitary (U : Matrix G G ℂ) : Prop := U ∈ Matrix.unitaryGroup G ℂ

/-- `P` is an orthogonal projector. -/
def IsProj (P : Matrix G G ℂ) : Prop := P * P = P ∧ Pᴴ = P

/-- `A ⊗ I`: the operator `A` on the first tensor factor. -/
def onFst (A : Matrix G G ℂ) : Matrix (G × H) (G × H) ℂ := A ⊗ₖ (1 : Matrix H H ℂ)

/-- `I ⊗ B`: the operator `B` on the second tensor factor. -/
def onSnd (B : Matrix H H ℂ) : Matrix (G × H) (G × H) ℂ := (1 : Matrix G G ℂ) ⊗ₖ B

/-- The tensor product `|v⟩ ⊗ |w⟩`. -/
def tensorVec (v : G → ℂ) (w : H → ℂ) : G × H → ℂ := fun p => v p.1 * w p.2

/-- The partial inner product `⟨h|_H |v⟩` with a basis vector of the second factor. -/
def braSnd (h : H) (v : G × H → ℂ) : G → ℂ := fun g => v (g, h)

/-- An operator transported along a bijection of bases (renaming / regrouping registers). -/
def reindexOp (e : G ≃ H) (A : Matrix G G ℂ) : Matrix H H ℂ := A.submatrix e.symm e.symm

/-- The Hadamard transform `H^{⊗n}`: `⟨x|H^{⊗n}|y⟩ = 2^{-n/2} (−1)^{⟨x,y⟩}`. -/
def hadamard (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun x y => (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * (-1) ^ bdot x y

/-- The bitwise `CNOT_{AB}` on two `n`-qubit registers (`A` control, `B` target):
`|a, b⟩ ↦ |a, b ⊕ a⟩`. -/
def cnotBits (n : ℕ) : Matrix (Bits n × Bits n) (Bits n × Bits n) ℂ :=
  basisMap fun p : Bits n × Bits n => (p.1, bxor p.2 p.1)

/-- `SWAP_{AB}` on two registers with the same basis. -/
def swapOp : Matrix (G × G) (G × G) ℂ := basisMap Prod.swap

/-- The query unitary `U_f : |x⟩|y⟩ ↦ |x⟩|y ⊕ f(x)⟩` of a function `f : X → {0,1}^m`. -/
def roUnitary {X : Type} [DecidableEq X] {m : ℕ} (f : X → Bits m) : Matrix (X × Bits m) (X × Bits m) ℂ :=
  basisMap fun p : X × Bits m => (p.1, bxor p.2 (f p.1))

/-- The uniform average `𝔼_{RO ← U(m)} F(RO)` over all functions `RO : X → {0,1}^m`
(`RO ← U(m)` restricted to the finite query domain `X`). -/
def avgRO (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) (F : (X → Bits m) → ℝ) : ℝ :=
  (∑ f : X → Bits m, F f) / (Fintype.card (X → Bits m) : ℝ)

end

end QROMSuccinctQMA


