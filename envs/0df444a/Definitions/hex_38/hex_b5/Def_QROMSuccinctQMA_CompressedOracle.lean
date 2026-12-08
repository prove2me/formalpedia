-- Prove2me | Definitions.hex_38.hex_b5.Def_QROMSuccinctQMA_CompressedOracle
-- name    : QROMSuccinctQMA_CompressedOracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:07.323431+00:00
-- url     : https://prove2.me/theorems/38b553e2-bbd4-55ba-8ee0-b856d930a260
-- title:
--   Zhandry's compressed oracle O_{XYD}, the projectors Π_NoCol, Π_t, Π_NoHatZero, and the preimage oracle Inv_{TDW} (Eqs. (4)-(5))
-- statement:
--   The database register D = ⊗_{x∈X} D[x] over a finite query domain X: each cell has basis {0,1}^m ∪ {⊥} (`Option (Bits m)`, `none = ⊥`), the initial database is all-⊥.
--   - F_{D[x]} = |0̂^m⟩⟨⊥| + |⊥⟩⟨0̂^m| + Σ_{y≠0^m} |ŷ⟩⟨ŷ| with |ŷ⟩ = 2^{−m/2} Σ_{y'} (−1)^{⟨y,y'⟩}|y'⟩; CNOT_{D[x]Y} XORs the cell into Y and is the identity on |⊥⟩.
--   - The compressed oracle O_{XYD} = Σ_x |x⟩⟨x|_X ⊗ F_{D[x]} CNOT_{D[x]Y} F_{D[x]} (`compO X m`).
--   - Π_NoCol projects onto databases with no two distinct x, x' with D[x] = D[x'] ≠ ⊥; Π_t onto databases with at most t non-⊥ entries; |0̂^m⟩⟨0̂^m| and |⊥⟩⟨⊥| on one cell; `siteOp x A` is A_{D[x]}; Π_NoHatZero = Π_x (I − |0̂^m⟩⟨0̂^m|)_{D[x]}.
--   - For X = {0,1}^n (ordered by binary value): Σ^{(y)}_x = ⊗_{x'<x}(I − |y⟩⟨y|)_{D[x']} ⊗ |y⟩⟨y|_{D[x]}, Σ^{(y)}_⊥ = I − Σ_x Σ^{(y)}_x, the purified measurement M^{(y)}_{DW} = Σ_x Σ^{(y)}_x ⊗ X^x_{M'} + Σ^{(y)}_⊥ ⊗ X_B with W = B M' (Eq. (4)), and Inv_{TDW} = Σ_y |y⟩⟨y|_T ⊗ M^{(y)}_{DW} (Eq. (5)).
-- source:
--   Chiesa and Hu, Succinct Arguments for QMA in the Quantum Random Oracle Model, arXiv:2609.37429v2, Section 2.3, pp. 8-9; Section 5.2, Eqs. (4)-(5), pp. 22-23; p. 26

import Mathlib
import Definitions.hex_9e.hex_8a.Def_QROMSuccinctQMA_Basic

set_option autoImplicit false

open scoped Kronecker Matrix

/-!
# Zhandry's compressed oracle and the preimage-extraction oracle `Inv`

Chiesa and Hu, arXiv:2609.37429v2, Section 2.3 (pp. 8-9), Section 5.2, Equations (4)-(5)
(pp. 22-23), and p. 26 (`Π_NoHatZero`).

* The random oracle has output length `m` and a finite query domain `X` (p. 8: "we often set the
  domain X to be a set of bit strings of bounded length").
* A database cell `D[x]` has basis `{0,1}^m ∪ {⊥}`, encoded as `Option (Bits m)` with `none = ⊥`;
  a database is `D : X → Option (Bits m)` (the basis of `⊗_{x∈X} D[x]`), initially all `⊥`.
* `|ŷ⟩ = 2^{-m/2} Σ_{y'} (−1)^{⟨y,y'⟩} |y'⟩`.
-/

namespace QROMSuccinctQMA

/-- The basis of one database cell `D[x]`: `{0,1}^m ∪ {⊥}` (`none = ⊥`). -/
abbrev Cell (m : ℕ) := Option (Bits m)

/-- The basis of the database register `D = ⊗_{x ∈ X} D[x]`: arrays `X → {0,1}^m ∪ {⊥}`. -/
abbrev DB (X : Type) (m : ℕ) := X → Option (Bits m)

/-- The empty database `|⊥⟩ = ⊗_x |⊥⟩_{D[x]}`. -/
def botDB {X : Type} {m : ℕ} : DB X m := fun _ => none

noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `⟨y'|ŷ⟩ = 2^{-m/2} (−1)^{⟨y, y'⟩}`. -/
def hatAmp (m : ℕ) (y' y : Bits m) : ℂ := (((Real.sqrt 2)⁻¹ ^ m : ℝ) : ℂ) * (-1) ^ bdot y' y

/-- `F_{D[x]} = |0̂^m⟩⟨⊥| + |⊥⟩⟨0̂^m| + Σ_{y ∈ {0,1}^m ∖ {0^m}} |ŷ⟩⟨ŷ|` on one cell (p. 8). -/
def Fcell (m : ℕ) : Matrix (Cell m) (Cell m) ℂ :=
  Matrix.of fun a b => match a, b with
    | some a, none => hatAmp m a (zeros m)
    | none, some b => star (hatAmp m b (zeros m))
    | some a, some b =>
        ∑ y ∈ Finset.univ.filter (fun y : Bits m => y ≠ zeros m), hatAmp m a y * star (hatAmp m b y)
    | none, none => 0

/-- `CNOT_{D[x]Y}`: `|y_x⟩|y⟩ ↦ |y_x⟩|y ⊕ y_x⟩` for `y_x ∈ {0,1}^m`, identity on `|⊥⟩|y⟩`
(p. 8). Basis order: (cell `D[x]`, answer register `Y`). -/
def cnotCell (m : ℕ) : Matrix (Cell m × Bits m) (Cell m × Bits m) ℂ :=
  basisMap fun p : Cell m × Bits m => match p with
    | (some a, y) => (some a, bxor y a)
    | (none, y) => (none, y)

/-- `F_{D[x]} CNOT_{D[x]Y} F_{D[x]}` on (cell `D[x]`, answer register `Y`). -/
def cellQuery (m : ℕ) : Matrix (Cell m × Bits m) (Cell m × Bits m) ℂ :=
  onFst (Fcell m) * cnotCell m * onFst (Fcell m)

/-- The compressed oracle `O_{XYD} = Σ_{x ∈ X} |x⟩⟨x|_X ⊗ F_{D[x]} CNOT_{D[x]Y} F_{D[x]}`
(p. 8). Basis order: ((query register `X`, answer register `Y`), database `D`); the operator
acts as the identity on every cell `D[z]`, `z ≠ x`. -/
def compO (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) :
    Matrix ((X × Bits m) × DB X m) ((X × Bits m) × DB X m) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ (∀ z, z ≠ p.1.1 → p.2 z = q.2 z) then
      cellQuery m (p.2 p.1.1, p.1.2) (q.2 p.1.1, q.1.2)
    else 0

/-- A diagonal operator on the database: the projector onto the databases satisfying `P`. -/
def dbDiag {m : ℕ} (P : DB X m → Prop) [DecidablePred P] : Matrix (DB X m) (DB X m) ℂ :=
  Matrix.diagonal fun D => if P D then 1 else 0

/-- `D` has no collision: `S_NoCollision` (pp. 8-9), no two distinct `x ≠ x'` with
`D[x] ≠ ⊥`, `D[x'] ≠ ⊥` and `D[x] = D[x']`. -/
def NoCollision {m : ℕ} (D : DB X m) : Prop :=
  ∀ x x', x ≠ x' → D x ≠ none → D x' ≠ none → D x ≠ D x'

instance {m : ℕ} : DecidablePred (NoCollision (X := X) (m := m)) := fun D => by
  unfold NoCollision; infer_instance

/-- `Π_NoCol = Σ_{D ∈ S_NoCollision} |D⟩⟨D|` (p. 9). -/
def PiNoCol (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) : Matrix (DB X m) (DB X m) ℂ :=
  dbDiag (NoCollision (X := X) (m := m))

/-- The size `|D|`: the number of non-`⊥` entries (p. 8). -/
def dbSize {m : ℕ} (D : DB X m) : ℕ := (Finset.univ.filter fun x => D x ≠ none).card

/-- `Π_t = Σ_{|D| ≤ t} |D⟩⟨D|` (p. 9). -/
def PiSize (X : Type) [Fintype X] [DecidableEq X] (m t : ℕ) : Matrix (DB X m) (DB X m) ℂ :=
  dbDiag fun D : DB X m => dbSize D ≤ t

/-- `|0̂^m⟩⟨0̂^m|` on one cell (`⟨⊥|0̂^m⟩ = 0`). -/
def hatZeroProj (m : ℕ) : Matrix (Cell m) (Cell m) ℂ :=
  Matrix.of fun a b => match a, b with
    | some a, some b => hatAmp m a (zeros m) * star (hatAmp m b (zeros m))
    | _, _ => 0

/-- `|⊥⟩⟨⊥|` on one cell. -/
def botProj (m : ℕ) : Matrix (Cell m) (Cell m) ℂ :=
  Matrix.of fun a b => if a = none ∧ b = none then 1 else 0

/-- The tensor product `⊗_{x ∈ X} A_x` of one-cell operators, on the database. -/
def piOp {m : ℕ} (A : X → Matrix (Cell m) (Cell m) ℂ) : Matrix (DB X m) (DB X m) ℂ :=
  Matrix.of fun D D' => ∏ x, A x (D x) (D' x)

/-- `A_{D[x]}`: a one-cell operator acting on the cell `D[x]` (identity on the other cells). -/
def siteOp {m : ℕ} (x : X) (A : Matrix (Cell m) (Cell m) ℂ) : Matrix (DB X m) (DB X m) ℂ :=
  Matrix.of fun D D' => if ∀ z, z ≠ x → D z = D' z then A (D x) (D' x) else 0

/-- `Π_NoHatZero := Π_x (I_{D[x]} − |0̂^m⟩⟨0̂^m|_{D[x]})` (p. 26). -/
def PiNoHatZero (X : Type) [Fintype X] [DecidableEq X] (m : ℕ) : Matrix (DB X m) (DB X m) ℂ :=
  piOp fun _ : X => (1 - hatZeroProj m)

/-! ### The purified preimage measurement and `Inv` (Section 5.2), domain `X = {0,1}^n` -/

/-- `Σ^{(y)}_x = ⊗_{x' < x} (I − |y⟩⟨y|)_{D[x']} ⊗ |y⟩⟨y|_{D[x]}` (p. 23): as a diagonal
operator, the indicator that `x` is the first preimage of `y` in `D`. `{0,1}^n` is ordered by
binary value (`bitsVal`). -/
def sigmaFirst {n m : ℕ} (y : Bits m) (x : Bits n) (D : DB (Bits n) m) : ℂ :=
  if D x = some y ∧ ∀ x' : Bits n, bitsVal x' < bitsVal x → D x' ≠ some y then 1 else 0

/-- `Σ^{(y)}_⊥ = I_D − Σ_x Σ^{(y)}_x` (diagonal value). -/
def sigmaBot {n m : ℕ} (y : Bits m) (D : DB (Bits n) m) : ℂ :=
  1 - ∑ x : Bits n, sigmaFirst y x D

/-- The purified measurement `M^{(y)}_{DW} = Σ_x Σ^{(y)}_x ⊗ X^x_{M'} + Σ^{(y)}_⊥ ⊗ X_B`
(Eq. (4)), `W = B M'` with `B` one qubit and `M'` an `n`-qubit register. Basis order:
(`D`, (`B`, `M'`)). `X^x_{M'}` is `|u⟩ ↦ |u ⊕ x⟩`, `X_B` flips `B`. -/
def purMeas {n m : ℕ} (y : Bits m) :
    Matrix (DB (Bits n) m × (Bool × Bits n)) (DB (Bits n) m × (Bool × Bits n)) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      (∑ x : Bits n, sigmaFirst y x p.1 *
          (if p.2.1 = q.2.1 ∧ p.2.2 = bxor q.2.2 x then 1 else 0)) +
        sigmaBot y p.1 * (if p.2.1 = !q.2.1 ∧ p.2.2 = q.2.2 then 1 else 0)
    else 0

/-- `Inv_{TDW} = Σ_{y ∈ {0,1}^m} |y⟩⟨y|_T ⊗ M^{(y)}_{DW}` (Eq. (5)), with `T` an `m`-qubit
register. Basis order: (`T`, `D`, (`B`, `M'`)). -/
def invOp (n m : ℕ) :
    Matrix (Bits m × DB (Bits n) m × (Bool × Bits n)) (Bits m × DB (Bits n) m × (Bool × Bits n)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then purMeas p.1 (p.2.1, p.2.2) (q.2.1, q.2.2) else 0

end

end QROMSuccinctQMA


