-- Prove2me | Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13
-- name    : QMAQCMASpecForr_Section13
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:49:36.880646+00:00
-- url     : https://prove2.me/theorems/7a186a30-efb3-5be0-b918-81d5be9336e1
-- title:
--   The double difference set $\mathrm{diff}^2_y$ and the sandwiched single-query operators of Section 13
-- statement:
--   - $\Delta^{(y)}_{x,x'}=1_{x\oplus y}+1_{x'\oplus y}-1_x-1_{x'}$ (186); $\mathrm{diff}^2_y(w)=\{u\in\mathbb Z_{\ge0}^{2^n}:\exists(x,x'),\ x\notin\{x',x'\oplus y\},\ w=u+\Delta^{(y)}_{x,x'}\}$ (Definition 13.1).
--   - `onUS B` is $\mathrm{id}_A\otimes\mathrm{id}_U\otimes B$.
--   - `query1310 A R` $=\sum_yA|y\rangle\langle y|\otimes(\tilde X_{U_y}\otimes e_1(\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R)+\tilde Z_{U_y}\otimes e_0(\mathrm{Con}_R\tilde G^2_y\mathrm{Con}_R))$ on $A=\{0,1\}^n\times W$ (Lemma 13.10); `query1311 A R` the controlled version $\sum_{y,b}A|b,y\rangle\langle b,y|\otimes(\cdots)^b$ (Corollary 13.11).
-- source:
--   arXiv:2511.09551v2, Definition 13.1, p. 74; Lemma 13.10, p. 82; Corollary 13.11, p. 83

import Mathlib
import Definitions.hex_fe.hex_c5.Def_QMAQCMASpecForr_Poly

set_option autoImplicit false

/-!
Objects of Section 13 of Bostanci, Haferkamp, Nirkhe, Zhandry, *Separating QMA from QCMA with a
classical oracle* (arXiv:2511.09551v2, pp. 74–83): the `y`-double difference set (Definition 13.1),
`QE` projectors lifted to `A ⊗ U ⊗ S`, and the sandwiched single-query operators of Lemma 13.10
and Corollary 13.11.
-/

namespace QMAQCMASpecForr

open scoped BigOperators
open Matrix Classical

/-- `Δ^{(y)}_{x,x'} = 1_{x⊕y} + 1_{x'⊕y} − 1_x − 1_{x'} ∈ ℤ^{2^n}` (eq. (186)). -/
def deltaY {n : ℕ} (y x x' : Cube n) : Cube n → ℤ :=
  fun z => (if z = xorC x y then 1 else 0) + (if z = xorC x' y then 1 else 0) -
    (if z = x then 1 else 0) - (if z = x' then 1 else 0)

/-- The `y`-double difference set (Definition 13.1, eq. (187)):
`diff²_y(w) = {u ∈ ℤ^{2^n}_{≥0} : ∃ (x, x'), x ∉ {x', x' ⊕ y}, w = u + Δ^{(y)}_{x,x'}}`. -/
def diff2 {n : ℕ} (y : Cube n) (w : Cube n → ℕ) : Set (Cube n → ℕ) :=
  {u | ∃ x x' : Cube n, x ≠ x' ∧ x ≠ xorC x' y ∧
    ∀ z, (w z : ℤ) = (u z : ℤ) + deltaY y x x' z}

/-- An operator on `S`, acting as `id_A ⊗ id_U ⊗ B` on `A ⊗ U ⊗ S` (register `A` of type `X`). -/
noncomputable def onUS {X : Type} [Fintype X] [DecidableEq X] {n ℓ : ℕ}
    (B : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) :
    Matrix (X × UT n × Fock n ℓ) (X × UT n × Fock n ℓ) ℂ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix X X ℂ)
    (Matrix.kroneckerMap (· * ·) (1 : Matrix (UT n) (UT n) ℂ) B)

/-- The sandwiched query block `X̃_{U_y} ⊗ e₁(Con_R G̃²_y Con_R) + Z̃_{U_y} ⊗ e₀(Con_R G̃²_y Con_R)`
on `U ⊗ S`. -/
noncomputable def sandQ {n ℓ : ℕ} (R : ℝ) (y : Cube n) :
    Matrix (UT n × Fock n ℓ) (UT n × Fock n ℓ) ℂ :=
  Matrix.kroneckerMap (· * ·) (Xt y) (eOp true (Con R * Gt2 (ℓ := ℓ) y * Con R)) +
    Matrix.kroneckerMap (· * ·) (Zt y) (eOp false (Con R * Gt2 (ℓ := ℓ) y * Con R))

/-- The operator of Lemma 13.10 on `A ⊗ U ⊗ S`, with `A` the register `{0,1}^n × W` (query string
`y` and workspace): `∑_y A · |y⟩⟨y| ⊗ (X̃_{U_y} ⊗ e₁(…) + Z̃_{U_y} ⊗ e₀(…))`. -/
noncomputable def query1310 {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix (Cube n × W) (Cube n × W) ℂ) (R : ℝ) :
    Matrix ((Cube n × W) × UT n × Fock n ℓ) ((Cube n × W) × UT n × Fock n ℓ) ℂ :=
  ∑ y : Cube n, Matrix.kroneckerMap (· * ·)
    (A * Matrix.diagonal (fun a : Cube n × W => if a.1 = y then (1 : ℂ) else 0))
    (sandQ (ℓ := ℓ) R y)

/-- The operator of Corollary 13.11 on `A ⊗ U ⊗ S`, with `A` the register `{0,1} × {0,1}^n × W`:
`∑_{y,b} A · |b, y⟩⟨b, y| ⊗ (X̃_{U_y} ⊗ e₁(…) + Z̃_{U_y} ⊗ e₀(…))^b`. -/
noncomputable def query1311 {n ℓ : ℕ} {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix (Reg n W) (Reg n W) ℂ) (R : ℝ) :
    Matrix (Reg n W × UT n × Fock n ℓ) (Reg n W × UT n × Fock n ℓ) ℂ :=
  ∑ y : Cube n, ∑ b : Bool, Matrix.kroneckerMap (· * ·) (A * projBY b y)
    (if b then sandQ (ℓ := ℓ) R y else 1)

end QMAQCMASpecForr


