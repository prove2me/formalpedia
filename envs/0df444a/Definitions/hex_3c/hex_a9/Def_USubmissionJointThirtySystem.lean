-- Prove2me | Definitions.hex_3c.hex_a9.Def_USubmissionJointThirtySystem
-- name    : USubmissionJointThirtySystem
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:36:55.650498+00:00
-- url     : https://prove2.me/theorems/3ca9eab9-5e83-595f-81c5-88a92afa9de4
-- title:
--   U module Submission.JointThirtySystem
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_58.hex_ab.Def_USubmissionJointThirtyBasis

namespace GridRefinement.JointThirty.Linear

open Matrix Set Submodule
open OAI.PlanarUnitDistances.Radicals

universe u

variable {K F : Type u} [Field K] [CharZero K] [Field F] [CharZero F]

omit [CharZero F] in
theorem incMatrix_mulVec_eq (A : Fin 6 → F) (T : Fin 5 → F) (e : Edges) :
    ((incMatrix F) *ᵥ Sum.elim A T) e = A e.1 - T e.2 := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [incMatrix, Matrix.of_apply, incEntry, Sum.elim_inl, Sum.elim_inr,
    ite_mul, one_mul, zero_mul, neg_one_mul]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp [sub_eq_add_neg]

omit [CharZero F] in
theorem sum_treeVert_eq (x y : Vertices → F) (hy : y (.inr 4) = 0) :
    ∑ j : Fin 10, x (treeVert j) * y (treeVert j) = ∑ j : Vertices, x j * y j := by
  rw [Fintype.sum_sum_type]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, treeVert, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Fin.succ_zero_eq_one]
  change _ = (x (.inl 0) * y (.inl 0) + (x (.inl 1) * y (.inl 1) +
    (x (.inl 2) * y (.inl 2) + (x (.inl 3) * y (.inl 3) +
    (x (.inl 4) * y (.inl 4) + (x (.inl 5) * y (.inl 5) + 0)))))) +
      (x (.inr 0) * y (.inr 0) + (x (.inr 1) * y (.inr 1) +
      (x (.inr 2) * y (.inr 2) + (x (.inr 3) * y (.inr 3) +
      (x (.inr 4) * y (.inr 4) + 0)))))
  rw [hy, mul_zero]
  ring

/-- Square independence and the complement motion property force every
logarithmic difference in the simultaneous system to vanish. -/
theorem joint_solution_constants (f : K →+* F)
    (p : Fin 6 → K × K) (q : Fin 5 → K × K) (D : Edges → K) (R : Edges → F)
    (hR : ∀ e, R e ^ 2 = f (D e)) (hSI : SquareIndependent (edgeList D))
    (hc : eqOnComplement (fun i => (f (p i).1, f (p i).2)) (fun j => (f (q j).1, f (q j).2)))
    (H : Fin 6 → F × F) (U : Fin 5 → F × F) (A : Fin 6 → F) (T : Fin 5 → F)
    (heq : ∀ i j, bar (f (p i).1, f (p i).2) (f (q j).1, f (q j).2) (H i) (U j) =
      R (i,j) * (A i - T j)) : ∀ i j, A i = T j := by
  classical
  let pF := fun i => (f (p i).1, f (p i).2)
  let qF := fun j => (f (q j).1, f (q j).2)
  obtain ⟨ι, _, _, a, c, ha, hout, hd, hspan⟩ :=
    exists_complement_basis_minor p q (eqOnComplement_of_map f f.injective hc)
  obtain ⟨v, hv⟩ := exists_mulVec_submatrix_eq_map f (rigidMatrix p q) c hspan (velVec H U)
  rw [rigidMatrix_map] at hv
  let s : Vertices → F := Sum.elim A T - fun _ => T 4
  have hs : s (.inr 4) = 0 := sub_self _
  have hsys (e : Edges) : (((rigidMatrix pF qF).submatrix id c) *ᵥ v) e =
      R e * ((incMatrix F) *ᵥ s) e := by
    rw [hv, rigidMatrix_mulVec_velVec]
    have hsn : (incMatrix F) *ᵥ s = (incMatrix F) *ᵥ (Sum.elim A T) :=
      incMatrix_mulVec_normalize _
    rw [hsn, incMatrix_mulVec_eq]
    exact heq e.1 e.2
  let x : ι ⊕ Fin 10 → F := Sum.elim v (s ∘ treeVert)
  have hxrow (i : ι ⊕ Fin 10) :
      (jointMinor f R p q a c *ᵥ x) i =
      (((rigidMatrix pF qF).submatrix id c) *ᵥ v) (Sum.elim a treeEdge i) -
        R (Sum.elim a treeEdge i) * ((incMatrix F) *ᵥ s) (Sum.elim a treeEdge i) := by
    have hscalar (e : Edges) : (∑ j : Fin 10, -(R e * incEntry e (treeVert j)) * s (treeVert j)) =
        -(R e * ((incMatrix F) *ᵥ s) e) := by
      simp_rw [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum,
        sum_treeVert_eq (incEntry e) s hs]
      rfl
    cases i <;>
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type (α₁ := ι) (α₂ := Fin 10), x,
        Sum.elim_inl, Sum.elim_inr, jointMinor, Matrix.of_apply, Function.comp_apply,
        Matrix.submatrix_apply, id_eq, rigidMatrix] <;>
      (rw [hscalar, sub_eq_add_neg]; rfl)
  have hx : jointMinor f R p q a c *ᵥ x = 0 := by
    ext i
    rw [hxrow, hsys, sub_self, Pi.zero_apply]
  have hxzero := Matrix.eq_zero_of_mulVec_eq_zero
    (jointMinor_det_ne_zero f f.injective p q D R hR hSI a c ha hout hd) hx
  have hz (j : Fin 10) : s (treeVert j) = 0 := congrFun hxzero (.inr j)
  have hzall (j : Vertices) : s j = 0 := by
    have he : j = .inr 4 ∨ ∃ v, treeVert v = j := by
      have h : ∀ j : Vertices, j = .inr 4 ∨ ∃ v, treeVert v = j := by decide
      exact h j
    rcases he with rfl | ⟨v, rfl⟩
    · exact hs
    · exact hz v
  intro i j
  have hi : A i - T 4 = 0 := hzall (.inl i)
  have hj : T j - T 4 = 0 := hzall (.inr j)
  exact (sub_eq_zero.mp hi).trans (sub_eq_zero.mp hj).symm

end GridRefinement.JointThirty.Linear


