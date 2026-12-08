-- Prove2me | Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl
-- name    : AntiSymCheap_SchurWeyl
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:44.711746+00:00
-- url     : https://prove2.me/theorems/756eaee6-3a13-524e-9df1-629253036fe6
-- title:
--   Content sums, isotypic components of qudit subsets, column-block antisymmetrizers $\Pi_A$, and Young's orthogonal form $D_\lambda(A(\lambda'))$
-- statement:
--   - Partitions $\lambda\vdash_d n$ are the published `Partition d n`; $\lambda'_j$ is the $j$-th column length, and $c(\lambda)=\sum_{\square}(\text{column}-\text{row})$ is the content sum (Eq. (42)).
--   - $\Pi_\lambda$ is the published isotypic projector. For a set $S$ of qudits and $\mu\vdash|S|$, the projector onto the $\mu$-isotypic component of the qudits of $S$ is the same formula with the permutations acting on $S$. "The qudits of $\psi$ in $S$ are in the $(1,\dots,1)$-isotypic component" means that this projector, for the one-column $\mu$, fixes $\psi$ (p. 17).
--   - Column blocks: the consecutive position blocks of sizes $\lambda'_1,\lambda'_2,\dots$. $\Pi_A=\Pi^{\lambda'_1}_{\rm anti}\otimes\cdots\otimes\Pi^{\lambda'_{\lambda_1}}_{\rm anti}$ is the product of the block anti-symmetrizers (Eq. (86)).
--   - $D_\lambda$ is Young's orthogonal form on the Young-Yamanouchi basis (standard tableaux), from the published adjacent-transposition matrices (P78), extended to $S_n$ along a word of adjacent transpositions. $D_\lambda(A(S))=\frac1{|S|!}\sum\operatorname{sign}(\sigma)D_\lambda(\sigma)$ (Eq. (85)), and $D_\lambda(A(\lambda'))$ is the product over the column blocks (Eq. (86)).
--   - The column-ordered tableau $\lambda^\diamond$ numbers the boxes down the columns, left to right.
--
--   **Formalization Note** The word is chosen once per permutation. Young's orthogonal form is a representation, so the choice does not affect $D_\lambda$. Its sign convention gives $D_\lambda((i,i+1))|T\rangle=-|T\rangle$ when $i,i+1$ share a column, as in Eq. (108).
-- source:
--   arXiv:2610.06737v1, §4.1, pp. 15-17, Eqs. (39)-(44); Eqs. (85)-(87), p. 24; Appendix A, pp. 33-35, Eqs. (98), (107)-(108)

import Mathlib
import Definitions.hex_54.hex_92.Def_AntiSymCheap_Basic
import Definitions.hex_14.hex_8e.Def_QAlgorithms_Defs_SchurWeylDecomposition
import Definitions.hex_f5.hex_ac.Def_QAlgorithms_Papers_Independent_Intakenext100_P78

/-!
# Schur-Weyl objects: contents, isotypic components, column antisymmetrizers, Young's
orthogonal form

arXiv:2610.06737v1, §4.1 (pp. 15-17, Eqs. (39)-(44)), Eqs. (85)-(87) (p. 24), Appendix A
(pp. 33-35, Eqs. (98), (101), (107)-(108)).

* Partitions `λ ⊢_d n` are the published `QAlgorithms.Schur.Partition d n` (Young diagrams with
  `n` boxes and at most `d` rows). Rows and columns are `0`-based: `colLen j` is the paper's
  `λ'_{j+1}`, `rowLen 0` is `λ_1` (the number of columns).
* `Π_λ` is the published `isotypicProjector λ = (dim V_λ / n!) Σ_σ χ_λ(σ⁻¹) P_σ`, the central
  idempotent of the `λ`-isotypic component of `(ℂ^d)^{⊗n}` (basis independent, footnote 2).
* `D_λ` is Young's orthogonal form on the Young-Yamanouchi basis (standard tableaux), built from
  the published adjacent-transposition matrices `youngAdjacent` (P78), whose convention gives
  `D_λ((i,i+1))|T⟩ = −|T⟩` when `i, i+1` share a column of `T` (Eq. (108)).
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms.Schur

/-- p. 16, Eq. (42): the content sum `c(λ) = Σ_{□ ∈ λ} (column(□) − row(□))`. -/
def contentSum (μ : YoungDiagram) : ℤ :=
  ∑ b ∈ μ.cells, ((b.2 : ℤ) - (b.1 : ℤ))

/-- `λ'_1`, the length of the first column of `λ` (its number of rows). -/
def firstColLen (μ : YoungDiagram) : ℕ := μ.colLen 0

/-- The column lengths `λ'_1, λ'_2, …, λ'_{λ_1}` of `λ`. -/
def colList (μ : YoungDiagram) : List ℕ := (List.range (μ.rowLen 0)).map μ.colLen

/-- Eq. (86), p. 24: the `c`-th consecutive block of positions
`{Σ_{j<c} λ'_j, …, Σ_{j≤c} λ'_j − 1}` (`0`-based), the positions of column `c` when the boxes of
`λ` are numbered down the columns, left to right. -/
def colBlock {n : ℕ} (μ : YoungDiagram) (c : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p =>
    (∑ j ∈ Finset.range c, μ.colLen j) ≤ p.val ∧ p.val < ∑ j ∈ Finset.range (c + 1), μ.colLen j

/-- Eq. (86) and p. 24: `Π^{λ'_1}_anti ⊗ Π^{λ'_2}_anti ⊗ ⋯ ⊗ Π^{λ'_{λ_1}}_anti` on `(ℂ^d)^{⊗n}`,
the natural representation of `A(λ'_1, …, λ'_{λ_1})`: the product, over the columns of `λ`, of
the anti-symmetric projectors on the consecutive blocks. -/
def blockAntiProj (d : ℕ) {n : ℕ} (μ : YoungDiagram) : Op d n :=
  ((List.range (μ.rowLen 0)).map fun c => antiProjOn d (colBlock (n := n) μ c)).prod

/-- A one-column diagram `(1, 1, …, 1)`: every box lies in column `0`. -/
def IsOneColumn (μ : YoungDiagram) : Prop := ∀ b ∈ μ.cells, b.2 = 0

/-- A permutation of `Fin |S|` acting on the qudits of `S` (listed in increasing order), the
identity on the other qudits. -/
def embedPerm {n : ℕ} (S : Finset (Fin n)) (τ : Equiv.Perm (Fin S.card)) : Equiv.Perm (Fin n) :=
  τ.extendDomain (S.orderIsoOfFin rfl).toEquiv

/-- p. 17 (first paragraph): the projector onto the `μ`-isotypic component of the qudits in `S`
(`μ ⊢ |S|`), tensored with the identity on the other qudits: the published isotypic projector
formula `(dim V_μ / |S|!) Σ_τ χ_μ(τ⁻¹) P_τ` with `τ` acting on the qudits of `S`.
`Partition |S| |S|` contains every partition of `|S|`. -/
def subsetIsoProj (d : ℕ) {n : ℕ} (S : Finset (Fin n)) (μ : Partition S.card S.card) : Op d n :=
  ((Module.finrank ℂ (spechtSpace μ) : ℂ) / (S.card.factorial : ℂ)) •
    ∑ τ : Equiv.Perm (Fin S.card), spechtCharacter μ τ⁻¹ • permOp d n (embedPerm S τ)

/-- p. 17: "the qudits of `|ψ⟩` in `S` are in the `(1, 1, …, 1)`-isotypic component": projecting
those qudits onto the isotypic component of the one-column partition of `|S|` leaves `ψ`
unchanged. -/
def InColumnIsotypic (d : ℕ) {n : ℕ} (S : Finset (Fin n)) (ψ : Vec d n) : Prop :=
  ∃ μ : Partition S.card S.card, IsOneColumn μ.val ∧ subsetIsoProj d S μ *ᵥ ψ = ψ

/-! ## Young's orthogonal form -/

open QAlgorithms.Papers.Independent.Intakenext100.P78 in
/-- The boxes of `λ` as a set of pairs in `Fin n × Fin n` (row, column), the endpoint shape of
the published Young paths. -/
def shapeOf (n : ℕ) (μ : YoungDiagram) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun b => (b.1.val, b.2.val) ∈ μ

open QAlgorithms.Papers.Independent.Intakenext100.P78 in
/-- The Young-Yamanouchi basis of `V_λ`: standard Young tableaux of shape `λ`, as the published
`YoungEndpointPaths` (box `T i` holds the number `i`, `0`-based). -/
abbrev YYBasis (n : ℕ) (μ : YoungDiagram) := YoungEndpointPaths n (shapeOf n μ)

/-- The Young-Yamanouchi basis is finite. -/
instance instFintypeYYBasis (n : ℕ) (μ : YoungDiagram) : Fintype (YYBasis n μ) :=
  Fintype.ofFinite _

open QAlgorithms.Papers.Independent.Intakenext100.P78 in
/-- Every permutation of `Fin n` is a product of adjacent transpositions `(i, i+1)`. -/
theorem exists_adjacent_word {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ w : List (Fin n), (w.map fun i => Equiv.swap i (nextIndex i)).prod = σ := by
  cases n with
  | zero => exact ⟨[], Subsingleton.elim _ _⟩
  | succ m =>
    have hmem : σ ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hmem using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨[i.castSucc], ?_⟩
      have : nextIndex (i.castSucc) = i.succ := by
        unfold nextIndex
        rw [dif_pos (by simp)]
        ext; simp
      simp [this]
    | one => exact ⟨[], by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨wx, hwx⟩ := hx
      obtain ⟨wy, hwy⟩ := hy
      exact ⟨wx ++ wy, by simp [hwx, hwy]⟩

open QAlgorithms.Papers.Independent.Intakenext100.P78 in
/-- A chosen word of adjacent transpositions for `σ`. -/
def adjWord {n : ℕ} (σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  (exists_adjacent_word σ).choose

open QAlgorithms.Papers.Independent.Intakenext100.P78 in
/-- p. 33: `D_λ(σ)`, Young's orthogonal form of `σ ∈ S_n` on `V_λ`: the product of the published
Young orthogonal matrices of the adjacent transpositions of a word for `σ` (Young's orthogonal
form is a representation, so the word does not matter). -/
def youngRep {n : ℕ} (μ : YoungDiagram) (σ : Equiv.Perm (Fin n)) :
    Matrix (YYBasis n μ) (YYBasis n μ) ℂ :=
  ((adjWord σ).map (youngAdjacent (shapeOf n μ))).prod

/-- Eq. (85), p. 24, and p. 33: `D_λ(A(S))`, `A(S) = (1/|S|!) Σ_{σ fixing [n]∖S} sign(σ) σ`. -/
def youngAntisym {n : ℕ} (μ : YoungDiagram) (S : Finset (Fin n)) :
    Matrix (YYBasis n μ) (YYBasis n μ) ℂ :=
  ((S.card.factorial : ℂ)⁻¹) • ∑ σ ∈ fixingOutside S, signC σ • youngRep μ σ

/-- Eqs. (86), (98): `D_λ(A(λ'_1, λ'_2, …, λ'_{λ_1}))`, the product over the columns of `λ` of
the antisymmetrizers of the consecutive blocks. -/
def youngColAntisym (n : ℕ) (μ : YoungDiagram) : Matrix (YYBasis n μ) (YYBasis n μ) ℂ :=
  ((List.range (μ.rowLen 0)).map fun c => youngAntisym μ (colBlock (n := n) μ c)).prod

/-- p. 35: the column-ordered tableau `λ⋄`: the box in row `i`, column `c` holds the number
`Σ_{j<c} λ'_j + i` (`0`-based), i.e. `1, …, λ'_1` down the first column, then down the second
column, and so on. -/
def IsColumnOrdered {n : ℕ} (μ : YoungDiagram) (T : YYBasis n μ) : Prop :=
  ∀ p : Fin n, (∑ j ∈ Finset.range (T.val.val p).2.val, μ.colLen j) + (T.val.val p).1.val = p.val

end AntiSymCheap


