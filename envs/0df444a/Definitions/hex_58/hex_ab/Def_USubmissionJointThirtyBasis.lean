-- Prove2me | Definitions.hex_58.hex_ab.Def_USubmissionJointThirtyBasis
-- name    : USubmissionJointThirtyBasis
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T14:23:22.072771+00:00
-- url     : https://prove2.me/theorems/58ab3901-72fc-5d23-9e37-d1d82462f79f
-- title:
--   U module Submission.JointThirtyBasis
-- statement:
--   Modules of the unit-distance grid obstruction: the 6x5 grid obstruction (30 indexed edges), spanning-tree complement and radical separation assembled into Bound 30. mvp593/math unit-distance-grid (Rohan Arun construction).
-- source:
--   mvp593/math unit-distance-grid/publish (Apache-2.0; Rohan Arun construction). Retargeted to Lean v4.33.1/Mathlib 0df444a (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', posLog_le_posLog argument fix, convert fixes).

import Definitions.hex_7b.hex_1a.Def_USubmissionJointThirtyLinear

namespace GridRefinement.JointThirty.Linear

open Matrix Set Submodule

variable {K : Type*} [Field K]

omit [Field K] in
theorem velVec_surjective : Function.Surjective
    (fun (v : (Fin 6 → K × K) × (Fin 5 → K × K)) => velVec v.1 v.2) := by
  intro x
  refine ⟨(fun i => (x (.inl i, 0), x (.inl i, 1)),
    fun j => (x (.inr j, 0), x (.inr j, 1))), ?_⟩
  funext w
  rcases w with ⟨i, j⟩
  cases i <;> fin_cases j <;> rfl

theorem rigid_mulVec_eq_of_complement (p : Fin 6 → K × K) (q : Fin 5 → K × K)
    (hp : eqOnComplement p q) {x y : (Vertices × Fin 2) → K}
    (h : ∀ e : Edges, e ∉ tree → (rigidMatrix p q *ᵥ x) e = (rigidMatrix p q *ᵥ y) e) :
    rigidMatrix p q *ᵥ x = rigidMatrix p q *ᵥ y := by
  have hzero : rigidMatrix p q *ᵥ (x - y) = 0 := by
    obtain ⟨⟨H, U⟩, hHU⟩ := velVec_surjective (x - y)
    simp only at hHU
    have hb : ∀ e : Edges, e ∉ tree → bar (p e.1) (q e.2) (H e.1) (U e.2) = 0 := by
      intro e he
      rw [← rigidMatrix_mulVec_velVec, hHU, Matrix.mulVec_sub, Pi.sub_apply, h e he, sub_self]
    funext e
    rw [← hHU, rigidMatrix_mulVec_velVec]
    exact hp H U hb e.1 e.2
  rw [Matrix.mulVec_sub, sub_eq_zero] at hzero
  exact hzero

/-- A basis selected among the velocity columns has a nonsingular square minor
on complement rows whenever the complement equations imply all bar equations. -/
theorem exists_complement_basis_minor (p : Fin 6 → K × K) (q : Fin 5 → K × K)
    (hp : eqOnComplement p q) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι)
      (a : ι → Edges) (c : ι → Vertices × Fin 2),
      Function.Injective a ∧ (∀ i, a i ∉ tree) ∧
      (rigidMatrix p q |>.submatrix a c).det ≠ 0 ∧
      span K (range (fun i => (rigidMatrix p q).col (c i))) =
        span K (range (rigidMatrix p q).col) := by
  classical
  let M := rigidMatrix p q
  obtain ⟨ι, c, hci, hsp, hc⟩ := exists_linearIndependent' K M.col
  let : Finite ι := Finite.of_injective _ hci
  let : Fintype ι := Fintype.ofFinite ι
  let N : Matrix {e : Edges // e ∉ tree} ι K := M.submatrix Subtype.val c
  let M' : Matrix Edges ι K := M.submatrix id c
  have hM' : Function.Injective M'.mulVec := Matrix.mulVec_injective_iff.mpr hc
  have hN : Function.Injective N.mulVec := by
    have hmul (a : ι → K) (e : Edges) : (M' *ᵥ a) e =
        (M *ᵥ (fun v => ∑ i : ι, if c i = v then a i else 0)) e := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, M', Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      funext i
      simp [mul_ite]
    intro v w h
    apply hM'
    funext e
    rw [hmul, hmul]
    apply congrFun (rigid_mulVec_eq_of_complement p q hp (fun d hd => ?_)) e
    rw [← hmul, ← hmul]
    exact congrFun h ⟨d, hd⟩
  obtain ⟨a, hai, hdet⟩ := exists_det_row_minor N (Matrix.mulVec_injective_iff.mp hN)
  refine ⟨ι, inferInstance, inferInstance, Subtype.val ∘ a, c, Subtype.val_injective.comp hai,
    fun i => (a i).property, ?_, hsp⟩
  simpa only [N, Matrix.submatrix_submatrix, Function.comp_id] using hdet

section BaseChange

variable {F m n ι : Type*} [Field F] [Fintype n] [Fintype ι]

/-- A column basis over the coefficient field still spans every matrix output
once the matrix is mapped into a larger field. -/
theorem exists_mulVec_submatrix_eq_map (f : K →+* F) (M : Matrix m n K) (c : ι → n)
    (h : span K (range (fun i => M.col (c i))) = span K (range M.col)) (x : n → F) :
    ∃ y : ι → F, ((M.map f).submatrix id c) *ᵥ y = M.map f *ᵥ x := by
  classical
  have hcol (j : n) : M.col j ∈ span K (range (fun i => M.col (c i))) :=
    h.symm ▸ subset_span ⟨j, rfl⟩
  choose v hv using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (hcol j)
  have hentry (i : m) (j : n) : ∑ l : ι, v j l * M i (c l) = M i j := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply] using congrFun (hv j) i
  refine ⟨fun l => ∑ j : n, f (v j l) * x j, ?_⟩
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply, id_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← mul_assoc, mul_comm (f (M i (c _))) (f (v j _)), ← map_mul, ← Finset.sum_mul,
    ← map_sum, hentry]

end BaseChange

end GridRefinement.JointThirty.Linear


