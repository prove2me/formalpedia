-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Gunr.TraceDual.trace_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:41.615379+00:00
-- url     : https://prove2.me/submissions/02ab70e0-eb13-45ca-9a9b-cfb59720786f

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
import Theorems.hex_6c.hex_be.Thm_GlobalTheory_CompanionTheory_Gunr_TraceDual_repr_mul_mem
import Theorems.hex_1c.hex_75.Thm_GlobalTheory_CompanionTheory_Gunr_TraceDual_repr_basis_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr GlobalTheory.CompanionTheory.Gunr.TraceDual
open NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Gunr.TraceDual
theorem _root_.solution (O : Subring K) (b : Module.Basis (Fin d) K A)
    (hc : ∀ i j k, b.repr (b i * b j) k ∈ O) {x : A} (hx : ∀ k, b.repr x k ∈ O) :
    Algebra.trace K A x ∈ O := by
  rw [Algebra.trace_eq_matrix_trace b, Matrix.trace]
  refine O.sum_mem fun i _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul]
  exact repr_mul_mem O b hc hx (repr_basis_mem O b i) i
end GlobalTheory.CompanionTheory.Gunr.TraceDual
