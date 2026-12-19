-- Prove2me | Definitions.hex_48.hex_50.Def_CVQKD_TraceClass_MarginalPositive
-- name    : CVQKD_TraceClass_MarginalPositive
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:41.446061+00:00
-- url     : https://prove2.me/theorems/485085fc-3add-5eb4-998c-12161da4b7c0
-- title:
--   CVQKD definitions for TraceClass / MarginalPositive
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.MarginalPositive` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `familyMatrix_positive`, `marginal_eq_basis`, `marginal_positive` (3 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.MarginalPositive` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/MarginalPositive.lean#L14-L60

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I H F : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [DecidableEq I] [CompleteSpace H] in
/-- Any finite compression of a positive Hilbert-space operator is PSD. -/
theorem familyMatrix_positive {T : H →L[ℂ] H} (hT : T.IsPositive) (v : I → H) :
    Matrix.PosSemidef (fun a b => inner ℂ (v a) (T (v b))) := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext a b
    change conj (inner ℂ (v b) (T (v a))) = inner ℂ (v a) (T (v b))
    rw [inner_conj_symm]
    exact hT.isSymmetric (v a) (v b)
  · intro z
    have h := hT.inner_nonneg_right (∑ i, z i • v i)
    convert h using 1
    simp only [Matrix.mulVec, dotProduct, Pi.star_apply, map_sum, map_smul, inner_sum, sum_inner,
      inner_smul_left, inner_smul_right, Finset.mul_sum, RCLike.star_def]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring

omit [DecidableEq I] in
theorem marginal_eq_basis {κ : Type*} (b : HilbertBasis κ ℂ F) (T : TC (Blocks I F)) (a c : I) :
    marginal T a c = ∑' j, inner ℂ (insert a (b j)) (T.val (insert c (b j))) := by
  rw [marginal_apply, trace_eq_basis b]
  simp only [traceIn, block_apply, insert_inner]

/-- Positivity of the partial trace over an arbitrary complete Hilbert space.
No rank bound or spectral representation of the output operator is used. -/
theorem marginal_positive (T : TC (Blocks I F)) (hT : T.val.IsPositive) :
    (marginal T).PosSemidef := by
  let b := chosenBasis F
  let Q : basisIndex F → Matrix I I ℂ := fun j a c =>
    inner ℂ (insert a (b j)) (T.val (insert c (b j)))
  have hs : Summable Q := by
    apply Pi.summable.mpr
    intro a
    apply Pi.summable.mpr
    intro c
    simpa only [Q, insert_inner, block_apply] using diagonal_summable b (block T a c).property
  have he : marginal T = ∑' j, Q j := by
    ext a c
    rw [marginal_eq_basis b, tsum_apply hs, tsum_apply (Pi.summable.mp hs a)]
  rw [he, ← nonneg_iff_posSemidef]
  apply tsum_nonneg
  intro j
  exact (familyMatrix_positive hT (fun a => insert a (b j))).nonneg

end CVQKD.TraceClass


