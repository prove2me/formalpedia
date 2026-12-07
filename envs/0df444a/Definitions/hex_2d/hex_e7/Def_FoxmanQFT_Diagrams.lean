-- Prove2me | Definitions.hex_2d.hex_e7.Def_FoxmanQFT_Diagrams
-- name    : FoxmanQFT_Diagrams
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:10.331478+00:00
-- url     : https://prove2.me/theorems/2de7c2f6-b99d-55b8-9b34-fe2ace0d964f
-- title:
--   Generator diagrams $s_i,p_i,b_i,e_i,f_i$, closure $\mathrm{cl}(D^{\mathrm{op}}E)$, unscaled basis and Gram matrices
-- statement:
--   Let $n$ be the number of columns, numbered $1,\dots,n$. The **generator diagrams** of the diagram algebras (Lemma 4.5, Eq. (4.2), p. 24) are: the swap $s_i$ (columns $i,i+1$ crossed), the point $p_i$ ($\{i\}$ and $\{i'\}$ singleton blocks), the bridge $b_i$ (one block $\{i,i+1,i',(i+1)'\}$) and the contraction of two columns $i\neq j$ (blocks $\{i,j\}$ and $\{i',j'\}$); in each, every other column is a vertical strand $\{k,k'\}$. The contraction $e_i$ is the one of the columns $i,i+1$, and $f_i$ contracts a left with a right column of a walled Brauer diagram.
--
--   For the half partition algebra $P_{n-1/2}(d)$ the propagating number omits the block of $n,n'$ (p. 23): $\mathrm{pn}_{1/2}(D)=\mathrm{pn}(D)-1$. The **closure** $\mathrm{cl}(D^{\mathrm{op}}E)$ (Lemma 4.20) is the three-row stack of $D^{\mathrm{op}}$ over $E$ with the top vertex $k$ identified with the bottom vertex $k'$; $\mathrm{cc}$ counts its connected components, middle vertices included.
--
--   The **unscaled diagram basis** $\{D\}$ (footnote 20, Example 3.2), the Euclidean norm $\|v\|_2$, and the Gram matrices of Corollary 4.23: $G_0(\mathcal B(A))$ and $G^{\mathrm{op}}_{\mathbf S}(\mathcal B(A))$ of the scaled diagram basis, and $G^{\mathrm{op}}_{\mathbf S}(F(A))$, $G_0(F(A))$ of the rescaled Fourier basis $F(A)=\{E^\rho_{ij}/\sqrt{m_\rho}\}$.
--
--   These are the objects in which Sections 3–4 and Appendix A of the paper are stated.
--
--   **Formalization Note** Diagrams, products, the Schur representation and the scaled basis are the published `SemisimpleQFT_Diagram`; generators are defined as kernels of a labelling of the vertices.
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, pp. 19, 22–24, 28–29

import Definitions.hex_bc.hex_5c.Def_SemisimpleQFT_Circuit

/-!
# Generator diagrams, closures, Gram matrices for the diagram algebras

Foxman, Nehoran, Ding, *Efficient Quantum Fourier Transforms For Semisimple Algebras*,
arXiv:2605.05337v2, Sections 3–4 and Appendix A (pp. 18–29, 53).

Builds on the public definitions `SemisimpleQFT_Fourier` and `SemisimpleQFT_Diagram`
(partition diagrams `Diagram n` on the vertices `Bool × Fin n`, the diagram algebras
`diagramAlgebra S d`, the scaled computational basis `diagBasis S d`, the Schur representation).

* Columns are numbered `1, …, n` as in the paper; the vertex `(false, j)` is the top vertex
  `j + 1`, the vertex `(true, j)` the bottom vertex `(j + 1)'`.
* `swapGen n i` is the swap `s_i` of columns `i, i+1`; `pointGen n i` the point diagram `p_i`
  (the top and bottom vertex of column `i` are singletons); `bridgeGen n i` the bridge `b_i`
  (columns `i, i+1` form one block of four vertices); `contrGen n i j` the contraction of the
  columns `i ≠ j` (`{i, j}` and `{i', j'}` are blocks). Every other column is a vertical strand.
  `e_i = contrGen n i (i+1)` (PDF p. 23) and `f_i` is a contraction of a left and a right column
  of a walled Brauer diagram (PDF p. 24).
-/

set_option warn.classDefReducibility false

namespace FoxmanQFT

open SemisimpleQFT
open scoped BigOperators ComplexConjugate

variable {n : ℕ}

/-- The paper's (1-based) column number of a vertex. -/
def col (v : Vertex n) : ℕ := v.2.val + 1

/-- The swap of the numbers `i` and `i + 1`. -/
def swapNat (i j : ℕ) : ℕ := if j = i then i + 1 else if j = i + 1 then i else j

/-- PDF p. 23 (Lemma 4.5): the swap diagram `s_i`, joining the top vertex of column `j` with the
bottom vertex of column `s(j)`, `s` the transposition of `i` and `i + 1`. -/
def swapGen (n i : ℕ) : Diagram n :=
  Setoid.ker fun v : Vertex n => if v.1 then swapNat i (col v) else col v

/-- PDF p. 23 (Lemma 4.5): the point diagram `p_i`: `{i}` and `{i'}` are blocks, every other
column is a vertical strand. -/
def pointGen (n i : ℕ) : Diagram n :=
  Setoid.ker fun v : Vertex n => if col v = i then (if v.1 then n + 2 else n + 1) else col v

/-- PDF p. 23 (Lemma 4.5): the bridge diagram `b_i`: `{i, i+1, i', (i+1)'}` is a block, every
other column is a vertical strand. -/
def bridgeGen (n i : ℕ) : Diagram n :=
  Setoid.ker fun v : Vertex n => if col v = i + 1 then i else col v

/-- PDF pp. 23–24: the contraction of the columns `i` and `j` (`i ≠ j`): `{i, j}` and `{i', j'}`
are blocks, every other column is a vertical strand. `e_i = contrGen n i (i+1)` (Eq. (4.2)),
`f_i` (PDF p. 24) contracts a left with a right column. -/
def contrGen (n i j : ℕ) : Diagram n :=
  Setoid.ker fun v : Vertex n => if col v = i ∨ col v = j then (if v.1 then n + 2 else n + 1) else col v

/-- PDF p. 23: the propagating number used in the half partition algebra `P_{n-1/2}(d)`: the
block containing `n` and `n'` is omitted. (For a diagram of `P_{n-1/2}(d)` with `n ≥ 1` that
block is propagating, so this is `pn D - 1`.) -/
noncomputable def pnHalf (D : Diagram n) : ℕ := pn D - 1

/-- Lemma 4.20 (PDF p. 28): the relation of the closure `cl(D^op E)`: the three-row stack of
`D^op` over `E` (rows `0, 1, 2`), with the top vertex `k` (row `0`) identified with the bottom
vertex `k'` (row `2`) for every column `k`. -/
def closureRel (D E : Diagram n) (a b : Fin 3 × Fin n) : Prop :=
  stackRel (op D) E a b ∨ (a.1 = 0 ∧ b.1 = 2 ∧ a.2 = b.2)

/-- Lemma 4.20 (PDF p. 28): the closure `cl(D^op E)` as a partition of the vertices of the
stack, middle row included. -/
def closure (D E : Diagram n) : Setoid (Fin 3 × Fin n) :=
  Relation.EqvGen.setoid (closureRel D E)

/-- `cc(cl(D^op E))`: the number of connected components of the closure (middle vertices
included). -/
noncomputable def ccClosure (D E : Diagram n) : ℕ := Nat.card (Quotient (closure D E))

/-- Footnote 20 and Example 3.2 (PDF p. 19): the unscaled diagram basis `{D}_{D ∈ S}` of the
diagram algebra spanned by `S` (the coordinate of `x` along `D` is its coefficient `x D 1`). -/
noncomputable def diagBasisUnscaled (S : Set (Diagram n)) (d : ℕ) :
    CompBasis (diagramAlgebra S d) S where
  vec D := diag S d D
  coord :=
    { toFun := fun x D => x.1 D.1 (one n)
      map_add' := by
        intro x y
        funext D
        simp
      map_smul' := by
        intro c x
        funext D
        simp }

/-- The Euclidean norm `‖v‖₂ = (Σ_i |v_i|²)^{1/2}` of a vector (PDF p. 53). -/
noncomputable def vnorm {α : Type*} [Fintype α] (v : α → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖v i‖ ^ 2)

/-- Corollary 4.23 (PDF p. 29): the Gram matrix `G_0(B(A))` of the scaled diagram basis for the
computational inner product. -/
noncomputable def compGramBasis (S : Set (Diagram n)) (d : ℕ) : Matrix S S ℂ :=
  Matrix.of fun D E => (diagBasis S d).inner ((diagBasis S d).vec D) ((diagBasis S d).vec E)

/-- Corollary 4.23 (PDF p. 29): the Gram matrix `G^op_S(B(A))` of the scaled diagram basis for the
Schur inner product `⟨a, b⟩^op_S = Tr(S(a)† S(b))`. -/
noncomputable def schurGramBasis (S : Set (Diagram n)) (d : ℕ) : Matrix S S ℂ :=
  Matrix.of fun D E => schurInner d ((diagBasis S d).vec D).1 ((diagBasis S d).vec E).1

section FourierGram

variable {S : Set (Diagram n)} {d : ℕ} {Λ : Type*} {J : Type*} [Fintype J] [DecidableEq J]

/-- Corollary 4.23 (PDF p. 29): the Gram matrix `G^op_S(F(A))` of the rescaled Fourier basis
`F(A) = {E^ρ_{ij}/√m_ρ}` for the Schur inner product. -/
noncomputable def schurGramFourier (F : FourierData (diagramAlgebra S d) Λ J) :
    Matrix F.Idx F.Idx ℂ :=
  Matrix.of fun p q => schurInner d (F.EI p).1 (F.EI q).1 /
    ((Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F q.row) : ℂ))

/-- Corollary 4.23 (PDF p. 29): the Gram matrix `G_0(F(A))` of the rescaled Fourier basis
`F(A) = {E^ρ_{ij}/√m_ρ}` for the computational inner product of the scaled diagram basis. -/
noncomputable def compGramFourier (F : FourierData (diagramAlgebra S d) Λ J) :
    Matrix F.Idx F.Idx ℂ :=
  Matrix.of fun p q => (diagBasis S d).inner (F.EI p) (F.EI q) /
    ((Real.sqrt (schurMult F p.row) : ℂ) * (Real.sqrt (schurMult F q.row) : ℂ))

end FourierGram

end FoxmanQFT


