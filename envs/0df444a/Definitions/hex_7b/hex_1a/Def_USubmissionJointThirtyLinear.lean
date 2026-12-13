-- Prove2me | Definitions.hex_7b.hex_1a.Def_USubmissionJointThirtyLinear
-- name    : USubmissionJointThirtyLinear
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:22:31.102653+00:00
-- url     : https://prove2.me/theorems/7b1ac805-f66e-58c5-aa26-353abea555f9
-- title:
--   U module Submission.JointThirtyLinear
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_65.hex_92.Def_USubmissionJointThirtyDefs
import Definitions.hex_83.hex_14.Def_USubmissionJointThirtyMinor
import Definitions.hex_a6.hex_04.Def_USubmissionOAIGeometryUnitDistancesRadicals

namespace GridRefinement.JointThirty
namespace Linear

/-!
# Sign projection for radical-weighted determinants

Linear-algebra seam for the 6 × 5 (30 edge) unit-distance bound.

The rigidity and radical-weighted incidence matrices of the grid have entries in a field `E`
carrying one square root `R e` per edge.  Every such root is negated by a field automorphism
`σ e` which fixes the base-field entries and fixes all the other roots.  Consequently a
determinant which depends on a single root `R = R e` only through one row splits into an even
part and an odd part, and vanishing of the determinant forces both parts to vanish.  This file
contains this single-row projection, its extension to any simultaneous, row-by-row projection
of several rows, and the resulting nonsingularity criterion for the combined rigidity /
weighted-incidence minor.

## Main results

* `det_updateRow_projections_zero` : single-row projection.
* `det_projection_zero` : simultaneous row-by-row projection over a `Finset`.
* `det_ne_zero_of_block_projection` : if the projected matrix is block diagonal with two
  nonsingular diagonal blocks, the original combined matrix is nonsingular.
-/

section SignProjection

variable {E : Type*} [Field E] [CharZero E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Single-row sign projection.**  Suppose the `i`-th row of the square matrix `M` is
`P + R • Q`, that `σ` negates `R`, fixes every `P` and `Q` entry and fixes all other rows of
`M`.  Then replacing the `i`-th row by its even part `P` or by its odd coefficient `Q`
preserves vanishing of the determinant.

The two replacements correspond to adding, respectively subtracting, the flipped matrix
(`σ.mapMatrix M`, whose `i`-th row is `P - R • Q`) and dividing by `2`, respectively by `2R`. -/
theorem det_updateRow_projections_zero
    (σ : E ≃+* E) (M : Matrix ι ι E) (i : ι) (P Q : ι → E) (R : E)
    (hR : R ≠ 0) (hflip : σ R = -R)
    (hrow : ∀ j, M i j = P j + R * Q j)
    (hfix : ∀ k, k ≠ i → ∀ j, σ (M k j) = M k j)
    (hP : ∀ j, σ (P j) = P j) (hQ : ∀ j, σ (Q j) = Q j)
    (h0 : M.det = 0) :
    (M.updateRow i P).det = 0 ∧ (M.updateRow i Q).det = 0 := by
  -- The `i`-th row is `P + R • Q`, so `M` is the row update of itself by that row.
  have hM : M.updateRow i (P + R • Q) = M := by
    ext k j
    rw [Matrix.updateRow_apply]
    by_cases hk : k = i
    · rw [if_pos hk, hk, hrow j, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · rw [if_neg hk]
  -- The flipped matrix is the row update by the odd difference `P - R • Q`.
  have hM' : σ.toRingHom.mapMatrix M = M.updateRow i (P - R • Q) := by
    ext k j
    by_cases hk : k = i
    · subst hk
      calc (σ.toRingHom.mapMatrix M) k j = σ (M k j) := rfl
        _ = σ (P j + R * Q j) := by rw [hrow j]
        _ = σ (P j) + σ R * σ (Q j) := by rw [map_add, map_mul]
        _ = P j - R * Q j := by rw [hflip, hP j, hQ j]; ring
        _ = (M.updateRow k (P - R • Q)) k j := by simp
    · have hkj : (M.updateRow i (P - R • Q)) k j = M k j := by
        rw [Matrix.updateRow_apply, if_neg hk]
      calc (σ.toRingHom.mapMatrix M) k j = σ (M k j) := rfl
        _ = M k j := hfix k hk j
        _ = (M.updateRow i (P - R • Q)) k j := hkj.symm
  -- Multilinear expansion in the `i`-th row.
  have hplus0 : (M.updateRow i (P + R • Q)).det =
      (M.updateRow i P).det + R * (M.updateRow i Q).det := by
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  have hplus : M.det = (M.updateRow i P).det + R * (M.updateRow i Q).det :=
    (congrArg Matrix.det hM).symm.trans hplus0
  have hdiff : (P - R • Q : ι → E) = P + (-R) • Q := by
    funext j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hminus : (M.updateRow i (P - R • Q)).det =
      (M.updateRow i P).det - R * (M.updateRow i Q).det := by
    rw [hdiff, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
    ring
  have hσdet : (M.updateRow i (P - R • Q)).det = 0 := by
    rw [← hM', ← RingHom.map_det, h0, map_zero]
  have h1 : (M.updateRow i P).det + R * (M.updateRow i Q).det = 0 := by
    rw [← hplus]
    exact h0
  have h2 : (M.updateRow i P).det - R * (M.updateRow i Q).det = 0 := by
    rw [← hminus]
    exact hσdet
  have hdP : (2 : E) * (M.updateRow i P).det = 0 := by
    linear_combination h1 + h2
  have hP0 : (M.updateRow i P).det = 0 := by
    have h2ne : (2 : E) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp hdP).resolve_left h2ne
  have hQ0 : (M.updateRow i Q).det = 0 := by
    have h3 : R * (M.updateRow i Q).det = 0 := by
      linear_combination h1 - hP0
    exact (mul_eq_zero.mp h3).resolve_left hR
  exact ⟨hP0, hQ0⟩

/-- **Simultaneous row projections.**  Let the rows of the square matrix `M` be indexed by `ι`
itself, with `M e = P e + R e • Q e` for every row `e`.  Let `σ e` negate `R e`, fix all `P`
and `Q` entries, and fix all other roots `R f` (`f ≠ e`).  Then replacing each row `e` by
either its even part `P e` or its odd coefficient `Q e` (the choice being the function `T`)
preserves vanishing of the determinant. -/
theorem det_projection_zero
    (σ : ι → E ≃+* E) (M : Matrix ι ι E) (P Q T : ι → ι → E) (R : ι → E)
    (hR : ∀ e, R e ≠ 0)
    (hflip : ∀ e, σ e (R e) = -R e)
    (hfixR : ∀ e f, e ≠ f → σ e (R f) = R f)
    (hfixP : ∀ e f j, σ e (P f j) = P f j)
    (hfixQ : ∀ e f j, σ e (Q f j) = Q f j)
    (hrow : ∀ e j, M e j = P e j + R e * Q e j)
    (hT : ∀ e, T e = P e ∨ T e = Q e)
    (h0 : M.det = 0) :
    (Matrix.of T).det = 0 := by
  classical
  -- Rows of the projection are fixed by the flips of all the other rows.
  have hfixT : ∀ (e f : ι), e ≠ f → ∀ j, σ e (T f j) = T f j := by
    intro e f hef j
    rcases hT f with h | h
    · rw [h]
      exact hfixP e f j
    · rw [h]
      exact hfixQ e f j
  have hfixSum : ∀ (e f : ι), e ≠ f → ∀ j,
      σ e (P f j + R f * Q f j) = P f j + R f * Q f j := by
    intro e f hef j
    rw [map_add, map_mul, hfixP e f j, hfixR e f hef, hfixQ e f j]
  -- Process the rows one at a time; `S` is the set of already projected rows.
  have key : ∀ S : Finset ι, ∀ N : Matrix ι ι E,
      (∀ e j, N e j = (if e ∈ S then T e j else P e j + R e * Q e j)) → N.det = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro N hN
      have hNM : N = M := by
        ext e j
        rw [hN e j]
        simpa using (hrow e j).symm
      rw [hNM]
      exact h0
    | insert e S he ih =>
      intro N hN
      -- Unproject the row `e`: this is the matrix for the smaller row set `S`.
      have hNinv : ∀ f j, (N.updateRow e (P e + R e • Q e)) f j
          = (if f ∈ S then T f j else P f j + R f * Q f j) := by
        intro f j
        rw [Matrix.updateRow_apply, hN f j]
        by_cases hf : f = e
        · rw [if_pos hf, hf, if_neg he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        · rw [if_neg hf]
          by_cases hfS : f ∈ S
          · rw [if_pos (Finset.mem_insert_of_mem hfS), if_pos hfS]
          · have hfi : f ∉ insert e S := fun h => by
              rcases Finset.mem_insert.mp h with h' | h'
              · exact hf h'
              · exact hfS h'
            rw [if_neg hfi, if_neg hfS]
      have hdet' : (N.updateRow e (P e + R e • Q e)).det = 0 := ih _ hNinv
      -- The row `e` of the unprojected matrix is fixed by the flip `σ e`.
      have hrow' : ∀ j, (N.updateRow e (P e + R e • Q e)) e j = P e j + R e * Q e j := by
        intro j
        rw [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hfixN' : ∀ k, k ≠ e → ∀ j,
          σ e ((N.updateRow e (P e + R e • Q e)) k j)
            = (N.updateRow e (P e + R e • Q e)) k j := by
        intro k hk j
        rw [Matrix.updateRow_ne hk, hN k j]
        by_cases hkS : k ∈ S
        · rw [if_pos (Finset.mem_insert_of_mem hkS)]
          exact hfixT e k (Ne.symm hk) j
        · have hki : k ∉ insert e S := fun h => by
            rcases Finset.mem_insert.mp h with h' | h'
            · exact hk h'
            · exact hkS h'
          rw [if_neg hki]
          exact hfixSum e k (Ne.symm hk) j
      have hstep := det_updateRow_projections_zero (σ e) (N.updateRow e (P e + R e • Q e))
        e (P e) (Q e) (R e) (hR e) (hflip e) hrow' hfixN'
        (fun j => hfixP e e j) (fun j => hfixQ e e j) hdet'
      -- Projecting row `e` again recovers `N`.
      have hNeq : (N.updateRow e (P e + R e • Q e)).updateRow e (T e) = N := by
        ext f j
        rw [Matrix.updateRow_apply]
        by_cases hf : f = e
        · rw [if_pos hf, hf, hN e j, if_pos (Finset.mem_insert_self e S)]
        · rw [if_neg hf, Matrix.updateRow_ne hf]
      rcases hT e with hT' | hT'
      · rw [← hNeq, hT']
        exact hstep.1
      · rw [← hNeq, hT']
        exact hstep.2
  exact key Finset.univ (Matrix.of T) (fun e j => by
    rw [if_pos (Finset.mem_univ e)]
    exact Matrix.of_apply T e j)

end SignProjection

section Assembly

variable {E : Type*} [Field E] [CharZero E]

/-- **Nonsingularity of the combined rigidity / weighted-incidence minor.**

The rows and the columns are both split in two blocks.  Row block `nP` carries the rigidity
coefficients `Pmat` on the velocity columns `nP` (and nothing on the scalar columns `nQ`),
row block `nQ` carries the incidence coefficients `Qmat` on the scalar columns (and nothing on
the velocity columns); every row is weighted by its own root `R e` on the `Q`-part.  If both
diagonal blocks are nonsingular, then the combined matrix `M` is nonsingular.

The proof projects each row onto its `P`-part (rows `nP`) or its `Q`-part (rows `nQ`) using the
sign changes of the roots; the projected matrix is block diagonal with determinantal product
`det Pmat * det Qmat ≠ 0`, so the determinant of `M` cannot vanish. -/
theorem det_ne_zero_of_block_projection
    {nP nQ : Type*} [Fintype nP] [DecidableEq nP] [Fintype nQ] [DecidableEq nQ]
    (σ : nP ⊕ nQ → E ≃+* E) (R : nP ⊕ nQ → E)
    (P Q : nP ⊕ nQ → nP ⊕ nQ → E)
    (Pmat : Matrix nP nP E) (Qmat : Matrix nQ nQ E)
    (M : Matrix (nP ⊕ nQ) (nP ⊕ nQ) E)
    (hR : ∀ e, R e ≠ 0)
    (hflip : ∀ e, σ e (R e) = -R e)
    (hfixR : ∀ e f, e ≠ f → σ e (R f) = R f)
    (hfixP : ∀ e f j, σ e (P f j) = P f j)
    (hfixQ : ∀ e f j, σ e (Q f j) = Q f j)
    (hrow : ∀ e j, M e j = P e j + R e * Q e j)
    (hP1 : ∀ (i i' : nP), P (Sum.inl i) (Sum.inl i') = Pmat i i')
    (hP2 : ∀ (i : nP) (j : nQ), P (Sum.inl i) (Sum.inr j) = 0)
    (hQ1 : ∀ (j : nQ) (i : nP), Q (Sum.inr j) (Sum.inl i) = 0)
    (hQ2 : ∀ (j j' : nQ), Q (Sum.inr j) (Sum.inr j') = Qmat j j')
    (hPdet : Pmat.det ≠ 0) (hQdet : Qmat.det ≠ 0) :
    M.det ≠ 0 := by
  classical
  intro h0
  -- Project the `P`-rows to their even part and the `Q`-rows to their coefficient part.
  let T : nP ⊕ nQ → nP ⊕ nQ → E := fun e =>
    match e with
    | Sum.inl _ => P e
    | Sum.inr _ => Q e
  have hT : ∀ e, T e = P e ∨ T e = Q e := by
    intro e
    cases e with
    | inl i => exact Or.inl rfl
    | inr j => exact Or.inr rfl
  have hproj := det_projection_zero σ M P Q T R hR hflip hfixR hfixP hfixQ hrow hT h0
  -- The projected matrix is block diagonal.
  have hTeq : Matrix.of T = Matrix.fromBlocks Pmat 0 0 Qmat := by
    ext e j
    cases e with
    | inl r =>
      cases j with
      | inl c => simp [T, hP1 r c]
      | inr c => simp [T, hP2 r c]
    | inr r =>
      cases j with
      | inl c => simp [T, hQ1 r c]
      | inr c => simp [T, hQ2 r c]
  rw [hTeq, Matrix.det_fromBlocks_zero₂₁] at hproj
  exact mul_ne_zero hPdet hQdet hproj

end Assembly

section Incidence

/-- Incidence entry of the `6 × 5` complete bipartite grid: `+1` at the left endpoint,
`-1` at the right endpoint, `0` elsewhere. -/
def incEntry {F : Type*} [Zero F] [One F] [Neg F] (e : Edges) (v : Vertices) : F :=
  Sum.elim (fun i => if e.1 = i then (1 : F) else 0)
    (fun j => if e.2 = j then (-1 : F) else 0) v

/-- The `30 × 11` incidence matrix of the complete bipartite graph. -/
def incMatrix (F : Type*) [Zero F] [One F] [Neg F] : Matrix Edges Vertices F :=
  Matrix.of fun e v => incEntry e v

/-- The ten tree edges, listed in child order (the tree is rooted at the right vertex `4`;
`treeEdge k` is the edge joining `treeVert k` to its parent). -/
def treeEdge : Fin 10 → Edges :=
  ![(2, 4), (3, 4), (4, 4), (5, 4), (4, 0), (4, 1), (5, 2), (5, 3), (0, 3), (1, 3)]

/-- The ten non-root vertices of the tree, in the order in which they occur as children
(the root, the right vertex `4`, is omitted). -/
def treeVert : Fin 10 → Vertices :=
  ![Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2,
    Sum.inr 3, Sum.inl 0, Sum.inl 1]

/-- The `10 × 10` square incidence minor of the tree: rows are the tree edges in child
order, columns the non-root vertices in the same order.  Every row has its child entry on the
diagonal and its parent entry (if the parent is not the root) strictly below it, so the minor
is lower triangular with diagonal entries `±1`, hence nonsingular. -/
def treeMinor (F : Type*) [Zero F] [One F] [Neg F] : Matrix (Fin 10) (Fin 10) F :=
  (incMatrix F).submatrix treeEdge treeVert

variable {F : Type*} [Field F]

lemma treeMinor_apply_eq_zero {i j : Fin 10} (hij : i < j) : treeMinor F i j = 0 := by
  fin_cases i <;> fin_cases j <;>
    simp_all [treeMinor, incMatrix, incEntry, treeEdge, treeVert]

lemma treeMinor_isLowerTriangular : (treeMinor F).IsLowerTriangular :=
  fun _ _ hij => treeMinor_apply_eq_zero hij

lemma treeMinor_apply_self_ne_zero (i : Fin 10) : treeMinor F i i ≠ 0 := by
  fin_cases i <;> simp [treeMinor, incMatrix, incEntry, treeEdge, treeVert]

/-- **The tree incidence minor is nonsingular** (over any field). -/
theorem treeMinor_det_ne_zero : (treeMinor F).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ treeMinor_isLowerTriangular]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => treeMinor_apply_self_ne_zero i

/-- A constant scalar vector is in the kernel of the incidence matrix (the row sums vanish). -/
theorem incMatrix_mulVec_const (c : F) :
    (incMatrix F).mulVec (fun _ : Vertices => c) = 0 := by
  ext e
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← Finset.sum_mul, Fintype.sum_sum_type]
  have hl : (∑ i : Fin 6, (if e.1 = i then (1 : F) else 0)) = 1 := by
    rw [Finset.sum_ite_eq]; simp
  have hr : (∑ j : Fin 5, (if e.2 = j then (-1 : F) else 0)) = -1 := by
    rw [Finset.sum_ite_eq]; simp
  simp only [incMatrix, Matrix.of_apply, incEntry, Sum.elim_inl, Sum.elim_inr, hl, hr]
  ring

/-- Normalising a scalar vector to vanish at the root (right vertex `4`) does not change its
incidence product: this is the ambiguity by the constant kernel. -/
theorem incMatrix_mulVec_normalize (a : Vertices → F) :
    (incMatrix F).mulVec (a - fun _ => a (Sum.inr 4))
      = (incMatrix F).mulVec a := by
  rw [Matrix.mulVec_sub, incMatrix_mulVec_const, sub_zero]

end Incidence

section Rigidity

variable {F : Type*} [Field F]

/-- The coefficient pair of a `bar` row at one endpoint: `(p.2 - q.2, p.1 - q.1)`, i.e. the
second coordinate difference acts on the first velocity component (the pairing used in `bar`). -/
def barCoeff (p q : F × F) : Fin 2 → F :=
  fun k => if k = 0 then p.2 - q.2 else p.1 - q.1

/-- The velocity vector of the `bar` equations: the first/second coordinate of `H i` on the
left vertex `Sum.inl i`, of `U j` on the right vertex `Sum.inr j`. -/
def velVec (H : Fin 6 → F × F) (U : Fin 5 → F × F) (w : Vertices × Fin 2) : F :=
  match w.1 with
  | Sum.inl i => if w.2 = 0 then (H i).1 else (H i).2
  | Sum.inr j => if w.2 = 0 then (U j).1 else (U j).2

/-- The rigidity row of the edge `e = (i,j)`: coefficient of each velocity entry in
`bar (p i) (q j) (H i) (U j)`. -/
def rigidEntry (p : Fin 6 → F × F) (q : Fin 5 → F × F) (e : Edges)
    (w : Vertices × Fin 2) : F :=
  match w.1 with
  | Sum.inl i => if e.1 = i then barCoeff (p e.1) (q e.2) w.2 else 0
  | Sum.inr j => if e.2 = j then -barCoeff (p e.1) (q e.2) w.2 else 0

/-- The `30 × 22` rigidity matrix of the `bar` system. -/
def rigidMatrix (p : Fin 6 → F × F) (q : Fin 5 → F × F) : Matrix Edges (Vertices × Fin 2) F :=
  Matrix.of fun e w => rigidEntry p q e w

/-- **The `bar` equations are the rigidity-matrix equations**: contracting the rigidity row of
an edge with the velocity vector reproduces `bar`. -/
theorem sum_rigidEntry_mul_velVec (p : Fin 6 → F × F) (q : Fin 5 → F × F)
    (H : Fin 6 → F × F) (U : Fin 5 → F × F) (e : Edges) :
    ∑ w : Vertices × Fin 2, rigidEntry p q e w * velVec H U w
      = bar (p e.1) (q e.2) (H e.1) (U e.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  have hleft (i : Fin 6) :
      (∑ k : Fin 2, rigidEntry p q e (Sum.inl i, k) * velVec H U (Sum.inl i, k))
        = if e.1 = i then
            (p e.1).2 * (H i).1 - (q e.2).2 * (H i).1
              + ((p e.1).1 * (H i).2 - (q e.2).1 * (H i).2) else 0 := by
    rw [Fin.sum_univ_two]
    by_cases h : e.1 = i
    · simp [rigidEntry, velVec, barCoeff, h]
      ring
    · simp [rigidEntry, velVec, h]
  have hright (j : Fin 5) :
      (∑ k : Fin 2, rigidEntry p q e (Sum.inr j, k) * velVec H U (Sum.inr j, k))
        = if e.2 = j then
            -((p e.1).2 * (U j).1 - (q e.2).2 * (U j).1
              + ((p e.1).1 * (U j).2 - (q e.2).1 * (U j).2)) else 0 := by
    rw [Fin.sum_univ_two]
    by_cases h : e.2 = j
    · simp [rigidEntry, velVec, barCoeff, h]
      ring
    · simp [rigidEntry, velVec, h]
  simp only [hleft, hright]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [Finset.mem_univ, bar]
  ring

end Rigidity

section Transport

variable {K L : Type*} [Field K] [Field L]

/-- `bar` is a polynomial expression, hence commutes with field homomorphisms. -/
theorem map_bar (f : K →+* L) (p q H U : K × K) :
    f (bar p q H U)
      = bar (f p.1, f p.2) (f q.1, f q.2) (f H.1, f H.2) (f U.1, f U.2) := by
  simp [bar]

/-- **Transport of `eqOnComplement` through a field homomorphism.**  If the complement
`bar` equations over `L = im f` imply all `bar` equations, then the same holds over `K`. -/
theorem eqOnComplement_of_map (f : K →+* L) (hf : Function.Injective f)
    {p : Fin 6 → K × K} {q : Fin 5 → K × K}
    (h : eqOnComplement (fun i => (f (p i).1, f (p i).2))
      (fun j => (f (q j).1, f (q j).2))) :
    eqOnComplement p q := by
  intro H U hHU i j
  have hHU' : ∀ e : Edges, e ∉ tree →
      bar (f (p e.1).1, f (p e.1).2) (f (q e.2).1, f (q e.2).2)
        (f (H e.1).1, f (H e.1).2) (f (U e.2).1, f (U e.2).2) = 0 := by
    intro e he
    rw [← map_bar f, hHU e he, map_zero]
  have := h (fun i => (f (H i).1, f (H i).2)) (fun j => (f (U j).1, f (U j).2)) hHU' i j
  rw [← map_bar f] at this
  exact hf (by simpa using this)

/-- The rigidity row of an edge commutes with field homomorphisms. -/
theorem rigidEntry_map (f : K →+* L) (p : Fin 6 → K × K) (q : Fin 5 → K × K)
    (e : Edges) (w : Vertices × Fin 2) :
    f (rigidEntry p q e w)
      = rigidEntry (fun i => (f (p i).1, f (p i).2))
          (fun j => (f (q j).1, f (q j).2)) e w := by
  obtain ⟨v, k⟩ := w
  cases v with
  | inl i =>
    by_cases h : e.1 = i
    · by_cases hk : k = 0 <;> simp [rigidEntry, barCoeff, h, hk]
    · simp [rigidEntry, h]
  | inr j =>
    by_cases h : e.2 = j
    · by_cases hk : k = 0 <;> simp [rigidEntry, barCoeff, h, hk]
    · simp [rigidEntry, h]

/-- The velocity vector commutes with field homomorphisms. -/
theorem velVec_map (f : K →+* L) (H : Fin 6 → K × K) (U : Fin 5 → K × K)
    (w : Vertices × Fin 2) :
    f (velVec H U w) = velVec (fun i => (f (H i).1, f (H i).2))
      (fun j => (f (U j).1, f (U j).2)) w := by
  obtain ⟨v, k⟩ := w
  cases v with
  | inl i => by_cases h : k = 0 <;> simp [velVec, h]
  | inr j => by_cases h : k = 0 <;> simp [velVec, h]

/-- The rigidity matrix is the image of the base-field rigidity matrix. -/
theorem rigidMatrix_map (f : K →+* L) (p : Fin 6 → K × K) (q : Fin 5 → K × K) :
    (rigidMatrix p q).map f
      = rigidMatrix (fun i => (f (p i).1, f (p i).2))
          (fun j => (f (q j).1, f (q j).2)) := by
  ext e w
  rw [Matrix.map_apply, rigidMatrix, rigidMatrix, Matrix.of_apply, Matrix.of_apply]
  exact rigidEntry_map f p q e w

/-- The rigidity-matrix equations are the `bar` equations. -/
theorem rigidMatrix_mulVec_velVec (p : Fin 6 → K × K) (q : Fin 5 → K × K)
    (H : Fin 6 → K × K) (U : Fin 5 → K × K) (e : Edges) :
    (rigidMatrix p q).mulVec (velVec H U) e = bar (p e.1) (q e.2) (H e.1) (U e.2) := by
  rw [Matrix.mulVec, dotProduct]
  exact sum_rigidEntry_mul_velVec p q H U e

end Transport


section MinorSelection

variable {K : Type*} [Field K]

/-- **Row selection for the rigidity matrix.**  For any linearly independent family `c` of
velocity columns of the rigidity matrix, there is an injective edge selection `s` on the same
index type whose square rigidity minor `Rig.submatrix s c` is nonsingular.  (The abstract
selection is `exists_det_row_minor` from `Submission/JointThirtyMinor.lean`.) -/
theorem exists_det_row_minor_rigid (p : Fin 6 → K × K) (q : Fin 5 → K × K)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (c : κ → Vertices × Fin 2)
    (h : LinearIndependent K fun i => (rigidMatrix p q).col (c i)) :
    ∃ s : κ → Edges, Function.Injective s ∧ ((rigidMatrix p q).submatrix s c).det ≠ 0 := by
  obtain ⟨s, hs, hdet⟩ :=
    exists_det_row_minor ((rigidMatrix p q).submatrix id c) (by
      have hcol : ((rigidMatrix p q).submatrix id c).col
          = (fun i => (rigidMatrix p q).col (c i)) := rfl
      rw [hcol]
      exact h)
  refine ⟨s, hs, ?_⟩
  rw [Matrix.submatrix_submatrix] at hdet
  simpa using hdet

end MinorSelection

universe u

section Joint

open OAI.PlanarUnitDistances.Radicals

variable {k F : Type u} [Field k] [CharZero k] [Field F] [CharZero F]

/-- Incidence entries commute with ring homomorphisms. -/
theorem map_incEntry (f : k →+* F) (e : Edges) (v : Vertices) :
    f (incEntry (F := k) e v) = incEntry (F := F) e v := by
  cases v with
  | inl i => by_cases h : e.1 = i <;> simp [incEntry, Sum.elim_inl, h]
  | inr j => by_cases h : e.2 = j <;> simp [incEntry, Sum.elim_inr, h]

/-- The list of edge lengths, in the order of `Fintype.equivFin`. -/
noncomputable abbrev edgeList (D : Edges → k) : List k :=
  List.ofFn fun i => D ((Fintype.equivFin Edges).symm i)

/-- The block-indexed joint minor over `F`. -/
def jointMinor (f : k →+* F) (R : Edges → F) (p : Fin 6 → k × k) (q : Fin 5 → k × k)
    {κ : Type*} (a : κ → Edges) (c : κ → Vertices × Fin 2) :
    Matrix (κ ⊕ Fin 10) (κ ⊕ Fin 10) F :=
  Matrix.of fun row col =>
    match row, col with
    | Sum.inl i, Sum.inl j => rigidEntry (fun u => (f (p u).1, f (p u).2))
        (fun v => (f (q v).1, f (q v).2)) (a i) (c j)
    | Sum.inl i, Sum.inr j => -(R (a i) * incEntry (a i) (treeVert j))
    | Sum.inr i, Sum.inl j => rigidEntry (fun u => (f (p u).1, f (p u).2))
        (fun v => (f (q v).1, f (q v).2)) (treeEdge i) (c j)
    | Sum.inr i, Sum.inr j => -(R (treeEdge i) * incEntry (treeEdge i) (treeVert j))

theorem jointMinor_det_ne_zero
    (f : k →+* F) (hf : Function.Injective f)
    (p : Fin 6 → k × k) (q : Fin 5 → k × k)
    (D : Edges → k) (R : Edges → F)
    (hR : ∀ e, R e ^ 2 = f (D e))
    (hSI : SquareIndependent (edgeList D))
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a : κ → Edges) (c : κ → Vertices × Fin 2)
    (ha : Function.Injective a) (hout : ∀ i, a i ∉ tree)
    (hdet : ((rigidMatrix p q).submatrix a c).det ≠ 0) :
    (jointMinor f R p q a c).det ≠ 0 := by
  classical
  have htree_mem : ∀ j : Fin 10, treeEdge j ∈ tree := by
    decide
  have htree_inj : Function.Injective treeEdge := by
    decide
  have hdslen : (edgeList D).length = Fintype.card Edges := List.length_ofFn
  let idx : Edges → Fin (edgeList D).length :=
    fun e => Fin.cast hdslen.symm (Fintype.equivFin Edges e)
  have hidx_inj : Function.Injective idx := by
    intro e e' h
    exact (Fintype.equivFin Edges).injective ((Fin.cast_inj hdslen.symm).mp h)
  let r : Fin (edgeList D).length → F :=
    fun i => R ((Fintype.equivFin Edges).symm (Fin.cast hdslen i))
  have hidx_r : ∀ e, r (idx e) = R e := by
    intro e
    show R ((Fintype.equivFin Edges).symm (Fin.cast hdslen (idx e))) = R e
    rw [show Fin.cast hdslen (idx e) = Fintype.equivFin Edges e from Fin.ext rfl]
    exact congrArg R ((Fintype.equivFin Edges).symm_apply_apply e)
  have hds_get' : ∀ i : Fin (edgeList D).length,
      (edgeList D).get i = D ((Fintype.equivFin Edges).symm (Fin.cast hdslen i)) := by
    intro i
    rw [List.get_ofFn]
  have hdsD : ∀ e, (edgeList D).get (idx e) = D e := by
    intro e
    rw [hds_get']
    rw [show Fin.cast hdslen (idx e) = Fintype.equivFin Edges e from Fin.ext rfl]
    exact congrArg D ((Fintype.equivFin Edges).symm_apply_apply e)
  have hr : ∀ i, r i ^ 2 = f ((edgeList D).get i) := by
    intro i
    rw [hds_get']
    exact hR _
  have hRne : ∀ e, R e ≠ 0 := by
    intro e h0
    have h1 : f (D e) = f 0 := by rw [← hR e, h0]; simp
    exact hSI.get_ne_zero (idx e) (by rw [hdsD]; exact hf h1)
  obtain ⟨E, b, R', σ, hb, hR', hfixb, hflip⟩ := actual_sign_changes hSI f r hr
  have hEz : CharZero E := RingHom.charZero E.subtype
  have hb_inj : Function.Injective b := by
    intro x y hxy
    apply hf
    rw [← hb x, ← hb y, hxy]
  -- ## Blocks
  let pE : Fin 6 → E × E := fun i => (b (p i).1, b (p i).2)
  let qE : Fin 5 → E × E := fun j => (b (q j).1, b (q j).2)
  let rowEdge : κ ⊕ Fin 10 → Edges := Sum.elim a treeEdge
  let ρ : κ ⊕ Fin 10 → E := fun row => R' (idx (rowEdge row))
  let σrow : κ ⊕ Fin 10 → E ≃+* E := fun row => σ (idx (rowEdge row))
  let P : κ ⊕ Fin 10 → κ ⊕ Fin 10 → E := fun row col =>
    match row, col with
    | Sum.inl i, Sum.inl j => rigidEntry pE qE (a i) (c j)
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr i, Sum.inl j => rigidEntry pE qE (treeEdge i) (c j)
    | Sum.inr _, Sum.inr _ => 0
  let Q : κ ⊕ Fin 10 → κ ⊕ Fin 10 → E := fun row col =>
    match row, col with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl i, Sum.inr j => -(incEntry (a i) (treeVert j))
    | Sum.inr _, Sum.inl _ => 0
    | Sum.inr i, Sum.inr j => -(incEntry (treeEdge i) (treeVert j))
  let M : Matrix (κ ⊕ Fin 10) (κ ⊕ Fin 10) E :=
    Matrix.of fun row col => P row col + ρ row * Q row col
  -- ## Edge bookkeeping
  have hrowEdge_inj : Function.Injective rowEdge := by
    intro x y hxy
    have hne : ∀ (i : κ) (j : Fin 10), a i ≠ treeEdge j := fun i j h =>
      hout i (h ▸ htree_mem j)
    rcases x with i | i <;> rcases y with j | j
    · exact congrArg Sum.inl (ha (by simpa [rowEdge] using hxy))
    · exact absurd (by simpa [rowEdge] using hxy) (hne i j)
    · exact absurd (by simpa [rowEdge] using hxy)
        (fun h : treeEdge i = a j => hne j i h.symm)
    · exact congrArg Sum.inr (htree_inj (by simpa [rowEdge] using hxy))
  have hρF : ∀ row, E.subtype (ρ row) = R (rowEdge row) := by
    intro row
    exact (hR' (idx (rowEdge row))).trans (hidx_r (rowEdge row))
  have hρl : ∀ i : κ, E.subtype (ρ (Sum.inl i)) = R (a i) := fun i => hρF (Sum.inl i)
  have hρr : ∀ i : Fin 10, E.subtype (ρ (Sum.inr i)) = R (treeEdge i) := fun i => hρF (Sum.inr i)
  have hρne : ∀ row, ρ row ≠ 0 := by
    intro row h0
    refine hRne (rowEdge row) ?_
    rw [← hρF row, h0]
    simp
  have hflipρ : ∀ row, σrow row (ρ row) = -ρ row := by
    intro row
    have h := hflip (idx (rowEdge row)) (idx (rowEdge row))
    simpa [σrow, ρ] using h
  have hfixρ : ∀ row row', row ≠ row' → σrow row (ρ row') = ρ row' := by
    intro row row' hne
    have hidxne : idx (rowEdge row) ≠ idx (rowEdge row') := fun h =>
      hne (hrowEdge_inj (hidx_inj h))
    have h := hflip (idx (rowEdge row)) (idx (rowEdge row'))
    rw [if_neg hidxne] at h
    simpa [σrow, ρ] using h
  -- ## Entry shapes
  have hPb : ∀ (e : Edges) (w : Vertices × Fin 2),
      rigidEntry pE qE e w = b (rigidEntry p q e w) := by
    intro e w
    exact (rigidEntry_map b p q e w).symm
  have hQb : ∀ (e : Edges) (v : Vertices),
      -(incEntry (F := E) e v) = b (-(incEntry (F := k) e v)) := by
    intro e v
    rw [map_neg, map_incEntry]
  have hfixP : ∀ row row' col, σrow row (P row' col) = P row' col := by
    intro row row' col
    rcases row' with i | i <;> rcases col with j | j
    · show σ (idx (rowEdge row)) (rigidEntry pE qE (a i) (c j))
        = rigidEntry pE qE (a i) (c j)
      rw [hPb, hfixb, ← hPb]
    · show σ (idx (rowEdge row)) (0 : E) = 0
      simp
    · show σ (idx (rowEdge row)) (rigidEntry pE qE (treeEdge i) (c j))
        = rigidEntry pE qE (treeEdge i) (c j)
      rw [hPb, hfixb, ← hPb]
    · show σ (idx (rowEdge row)) (0 : E) = 0
      simp
  have hfixQ : ∀ row row' col, σrow row (Q row' col) = Q row' col := by
    intro row row' col
    rcases row' with i | i <;> rcases col with j | j
    · show σ (idx (rowEdge row)) (0 : E) = 0
      simp
    · show σ (idx (rowEdge row)) (-(incEntry (a i) (treeVert j)))
        = -(incEntry (a i) (treeVert j))
      rw [hQb, hfixb, ← hQb]
    · show σ (idx (rowEdge row)) (0 : E) = 0
      simp
    · show σ (idx (rowEdge row)) (-(incEntry (treeEdge i) (treeVert j)))
        = -(incEntry (treeEdge i) (treeVert j))
      rw [hQb, hfixb, ← hQb]
  -- ## Nonsingular diagonal blocks
  have hPdet : ((rigidMatrix pE qE).submatrix a c).det ≠ 0 := by
    have hPmap : (rigidMatrix p q).map b = rigidMatrix pE qE := rigidMatrix_map b p q
    have h1 : (rigidMatrix pE qE).submatrix a c = ((rigidMatrix p q).submatrix a c).map b := by
      rw [← hPmap, Matrix.submatrix_map]
    rw [h1]
    have h2 : b (((rigidMatrix p q).submatrix a c).det)
        = (((rigidMatrix p q).submatrix a c).map b).det := RingHom.map_det b _
    intro h0
    rw [← h2] at h0
    exact hdet (hb_inj (by rw [h0, map_zero]))
  have hQdet : (-treeMinor E).det ≠ 0 := by
    have h1 : (-1 : E) ^ 10 = 1 := by norm_num
    rw [Matrix.det_neg, Fintype.card_fin, h1, one_mul]
    exact treeMinor_det_ne_zero
  have hMdet : M.det ≠ 0 :=
    det_ne_zero_of_block_projection σrow ρ P Q ((rigidMatrix pE qE).submatrix a c) (-treeMinor E)
      M hρne hflipρ hfixρ hfixP hfixQ (fun row col => rfl)
      (fun i i' => rfl) (fun i j => rfl) (fun j i => rfl) (fun j j' => rfl) hPdet hQdet
  -- ## Identification with the `F`-valued minor
  have hmapRigid : ∀ (e : Edges) (w : Vertices × Fin 2),
      E.subtype (rigidEntry pE qE e w)
        = rigidEntry (fun u => (f (p u).1, f (p u).2))
            (fun v => (f (q v).1, f (q v).2)) e w := by
    intro e w
    rw [rigidEntry_map]
    have hp : (fun u => (E.subtype (pE u).1, E.subtype (pE u).2))
        = fun u => (f (p u).1, f (p u).2) := by
      funext u
      have h1 : (pE u).1 = b (p u).1 := rfl
      have h2 : (pE u).2 = b (p u).2 := rfl
      rw [h1, h2]
      exact Prod.ext (hb (p u).1) (hb (p u).2)
    have hq : (fun v => (E.subtype (qE v).1, E.subtype (qE v).2))
        = fun v => (f (q v).1, f (q v).2) := by
      funext v
      have h1 : (qE v).1 = b (q v).1 := rfl
      have h2 : (qE v).2 = b (q v).2 := rfl
      rw [h1, h2]
      exact Prod.ext (hb (q v).1) (hb (q v).2)
    rw [hp, hq]
  have hmapRaw : ∀ (e : Edges) (v : Vertices),
      E.subtype (-(incEntry (F := E) e v)) = -(incEntry (F := F) e v) := by
    intro e v
    rw [map_neg, map_incEntry]
  have hmap : M.map E.subtype = jointMinor f R p q a c := by
    ext row col
    rcases row with i | i <;> rcases col with j | j
    · rw [Matrix.map_apply]
      show E.subtype (P (Sum.inl i) (Sum.inl j) + ρ (Sum.inl i) * Q (Sum.inl i) (Sum.inl j))
        = jointMinor f R p q a c (Sum.inl i) (Sum.inl j)
      rw [show jointMinor f R p q a c (Sum.inl i) (Sum.inl j)
        = rigidEntry (fun u => (f (p u).1, f (p u).2))
            (fun v => (f (q v).1, f (q v).2)) (a i) (c j) from rfl]
      rw [show Q (Sum.inl i) (Sum.inl j) = 0 from rfl, mul_zero, add_zero,
        show P (Sum.inl i) (Sum.inl j) = rigidEntry pE qE (a i) (c j) from rfl]
      exact hmapRigid (a i) (c j)
    · rw [Matrix.map_apply]
      show E.subtype (P (Sum.inl i) (Sum.inr j) + ρ (Sum.inl i) * Q (Sum.inl i) (Sum.inr j))
        = jointMinor f R p q a c (Sum.inl i) (Sum.inr j)
      rw [show jointMinor f R p q a c (Sum.inl i) (Sum.inr j)
        = -(R (a i) * incEntry (F := F) (a i) (treeVert j)) from rfl]
      rw [show P (Sum.inl i) (Sum.inr j) = 0 from rfl, zero_add,
        show Q (Sum.inl i) (Sum.inr j) = -(incEntry (F := E) (a i) (treeVert j)) from rfl]
      rw [map_mul, hmapRaw, hρl i]
      ring
    · rw [Matrix.map_apply]
      show E.subtype (P (Sum.inr i) (Sum.inl j) + ρ (Sum.inr i) * Q (Sum.inr i) (Sum.inl j))
        = jointMinor f R p q a c (Sum.inr i) (Sum.inl j)
      rw [show jointMinor f R p q a c (Sum.inr i) (Sum.inl j)
        = rigidEntry (fun u => (f (p u).1, f (p u).2))
            (fun v => (f (q v).1, f (q v).2)) (treeEdge i) (c j) from rfl]
      rw [show Q (Sum.inr i) (Sum.inl j) = 0 from rfl, mul_zero, add_zero,
        show P (Sum.inr i) (Sum.inl j) = rigidEntry pE qE (treeEdge i) (c j) from rfl]
      exact hmapRigid (treeEdge i) (c j)
    · rw [Matrix.map_apply]
      show E.subtype (P (Sum.inr i) (Sum.inr j) + ρ (Sum.inr i) * Q (Sum.inr i) (Sum.inr j))
        = jointMinor f R p q a c (Sum.inr i) (Sum.inr j)
      rw [show jointMinor f R p q a c (Sum.inr i) (Sum.inr j)
        = -(R (treeEdge i) * incEntry (F := F) (treeEdge i) (treeVert j)) from rfl]
      rw [show P (Sum.inr i) (Sum.inr j) = 0 from rfl, zero_add,
        show Q (Sum.inr i) (Sum.inr j) = -(incEntry (F := E) (treeEdge i) (treeVert j)) from rfl]
      rw [map_mul, hmapRaw, hρr i]
      ring
  intro h0
  have hsub : E.subtype M.det = (jointMinor f R p q a c).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det hmap
  exact hMdet (E.subtype_injective (by rw [hsub, h0, map_zero]))

end Joint

end Linear
end GridRefinement.JointThirty


