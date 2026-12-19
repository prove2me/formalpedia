-- Prove2me | Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
-- name    : CVQKD_TraceClass_Blocks
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:03.369153+00:00
-- url     : https://prove2.me/theorems/60d6ede1-7d6b-5cce-b629-1fd369d1dcff
-- title:
--   CVQKD definitions for TraceClass / Blocks
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Blocks` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Complete finite Hilbert direct sums, used as the explicit realization of C^I tensor F. The output Hilbert space F is never assumed finite dimensional. Specifically, it provides `Blocks`, `block`, `blockBasis`, `blockBasis_apply`, `blockFamily_orthogonal_eq_bot`, `blockFamily_orthonormal`, `block_add`, `block_apply`, `block_ext`, `block_smul`, and 18 further auxiliary declarations (28 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Blocks` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Blocks.lean#L13-L178

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

/-! Complete finite Hilbert direct sums, used as the explicit realization of
C^I tensor F. The output Hilbert space F is never assumed finite dimensional. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev Blocks (I F : Type*) := PiLp 2 (fun _ : I => F)

def coord (i : I) : Blocks I F →L[ℂ] F := PiLp.proj 2 (fun _ : I => F) i

def insert (i : I) : F →L[ℂ] Blocks I F := (coord i).adjoint

omit [Fintype I] [CompleteSpace F] in
@[simp] theorem coord_apply (i : I) (v : Blocks I F) : coord i v = v i := rfl

omit [Fintype I] [CompleteSpace F] in
@[simp] theorem blocks_sum_apply {α : Type*} (s : Finset α) (g : α → Blocks I F) (i : I) :
    (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := map_sum (coord i) g s

theorem insert_eq_single [DecidableEq I] (i : I) (f : F) :
    insert i f = PiLp.single 2 i f := by
  apply ext_inner_right ℂ
  intro v
  rw [insert, adjoint_inner_left, coord_apply]
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ hji
    rw [PiLp.single_eq_of_ne 2 hji, inner_zero_left]
  · simp

@[simp] theorem insert_apply [DecidableEq I] (i j : I) (f : F) :
    (insert i f) j = if j = i then f else 0 := by
  rw [insert_eq_single, PiLp.single_apply]

@[simp] theorem insert_adjoint (i : I) : (insert i (F := F)).adjoint = coord i :=
  adjoint_adjoint _

@[simp] theorem insert_inner (i : I) (f : F) (v : Blocks I F) :
    inner ℂ (insert i f) v = inner ℂ f (v i) := adjoint_inner_left _ _ _

@[simp] theorem inner_insert (i : I) (f : F) (v : Blocks I F) :
    inner ℂ v (insert i f) = inner ℂ (v i) f := adjoint_inner_right _ _ _

/-- Coordinates reconstruct every vector, including those with arbitrary
infinite-dimensional entries. -/
theorem sum_insert_coord (v : Blocks I F) : ∑ i, insert i (v i) = v := by
  classical
  ext j
  simp [insert_apply]

/-- Operator-valued matrix blocks as actual trace-class operators. -/
def block (T : TC (Blocks I F)) (a b : I) : TC F := crossMap (coord a) (coord b) T

@[simp] theorem block_sum {α : Type*} (s : Finset α) (T : α → TC (Blocks I F)) (a b : I) :
    block (∑ x ∈ s, T x) a b = ∑ x ∈ s, block (T x) a b :=
  map_sum (crossMap (coord (F := F) a) (coord (F := F) b)) T s

@[simp] theorem block_add (T S : TC (Blocks I F)) (a b : I) :
    block (T + S) a b = block T a b + block S a b :=
  map_add (crossMap (coord (F := F) a) (coord (F := F) b)) T S

@[simp] theorem block_smul (c : ℂ) (T : TC (Blocks I F)) (a b : I) :
    block (c • T) a b = c • block T a b :=
  map_smul (crossMap (coord (F := F) a) (coord (F := F) b)) c T

@[simp] theorem block_apply (T : TC (Blocks I F)) (a b : I) (f : F) :
    (block T a b).val f = (T.val (insert b f)) a := rfl

/-- The operator is determined by its finite matrix of F-valued blocks. -/
theorem block_ext {T S : TC (Blocks I F)}
    (h : ∀ a b, block T a b = block S a b) : T = S := by
  apply Subtype.ext
  ext v a
  have hv := congrArg (fun x => T.val x) (sum_insert_coord v)
  have hw := congrArg (fun x => S.val x) (sum_insert_coord v)
  rw [← hv, ← hw]
  simp only [map_sum]
  change coord a (∑ b, T.val (insert b (v b))) = coord a (∑ b, S.val (insert b (v b)))
  simp only [map_sum, coord_apply]
  apply Finset.sum_congr rfl
  intro b _
  exact congrArg (fun Q : TC F => Q.val (v b)) (h a b)

section Basis
variable {κ : Type*} (b : HilbertBasis κ ℂ F)

theorem blockFamily_orthonormal :
    Orthonormal ℂ (fun q : I × κ => insert q.1 (b q.2)) := by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨i, j⟩ ⟨a, c⟩
  simp only [insert_inner, insert_apply]
  by_cases h : i = a
  · subst a
    simp only [ite_true, Prod.mk.injEq, true_and]
    exact (orthonormal_iff_ite.mp b.orthonormal) j c
  · simp [h, inner_zero_right]

theorem blockFamily_orthogonal_eq_bot :
    (Submodule.span ℂ (Set.range (fun q : I × κ => insert q.1 (b q.2))))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  ext i
  apply b.repr.injective
  ext j
  simp only [HilbertBasis.repr_apply_apply, PiLp.zero_apply, inner_zero_right]
  have h := Submodule.inner_right_of_mem_orthogonal
    (Submodule.subset_span (show insert i (b j) ∈ Set.range (fun q : I × κ => insert q.1 (b q.2))
      from ⟨(i, j), rfl⟩)) hv
  simpa only [insert_inner] using h

def blockBasis : HilbertBasis (I × κ) ℂ (Blocks I F) :=
  HilbertBasis.mkOfOrthogonalEqBot (blockFamily_orthonormal b) (blockFamily_orthogonal_eq_bot b)

@[simp] theorem blockBasis_apply (q : I × κ) : blockBasis b q = insert q.1 (b q.2) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) q

end Basis

/-- A finite matrix acts on the finite register and leaves each F entry intact. -/
def liftMatrix (A : Matrix L I ℂ) : Blocks I F →L[ℂ] Blocks L F :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : L => F)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (fun l => ∑ i, A l i • coord i)

omit [Fintype L] [CompleteSpace F] in
@[simp] theorem liftMatrix_apply (A : Matrix L I ℂ) (v : Blocks I F) (l : L) :
    liftMatrix A v l = ∑ i, A l i • v i := by
  change (∑ i, A l i • coord i) v = _
  simp

omit [CompleteSpace F] in
@[simp] theorem liftMatrix_one [DecidableEq I] : liftMatrix (1 : Matrix I I ℂ) (F := F) = 1 := by
  classical
  ext v i
  simp [liftMatrix_apply, Matrix.one_apply]

omit [Fintype L] [CompleteSpace F] in
theorem liftMatrix_mul {O : Type*} [Fintype O] (A : Matrix L I ℂ) (B : Matrix I O ℂ) :
    liftMatrix (A * B) (F := F) = liftMatrix A ∘L liftMatrix B := by
  apply ContinuousLinearMap.ext
  intro v
  apply PiLp.ext
  intro l
  change liftMatrix (A * B) v l = liftMatrix A (liftMatrix B v) l
  simp only [liftMatrix_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem liftMatrix_adjoint (A : Matrix L I ℂ) :
    (liftMatrix A (F := F)).adjoint = liftMatrix Aᴴ := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_right ℂ
  intro w
  rw [adjoint_inner_left]
  simp only [PiLp.inner_apply, liftMatrix_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Matrix.conjTranspose_apply, starRingEnd_apply, star_star]
  rw [Finset.sum_comm]

omit [CompleteSpace F] in
theorem liftMatrix_add (A B : Matrix L I ℂ) :
    liftMatrix (A + B) (F := F) = liftMatrix A + liftMatrix B := by
  ext v l
  simp [liftMatrix_apply, add_smul, Finset.sum_add_distrib]

theorem liftMatrix_insert (A : Matrix L I ℂ) (i : I) (f : F) :
    liftMatrix A (insert i f) = ∑ l, A l i • insert l f := by
  classical
  apply PiLp.ext
  intro l
  change liftMatrix A (insert i f) l = coord l (∑ a, A a i • insert a f)
  simp [liftMatrix_apply, map_sum, insert_apply, smul_ite]

end CVQKD.TraceClass


