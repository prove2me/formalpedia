-- Prove2me | solution 1 for GlobalTheory.ClassFin.IdempotentCornerSection.map_linExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:50:38.849136+00:00
-- url     : https://prove2.me/submissions/f2930f03-35ce-424b-8b0c-132ffc236db2

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAutStableSLMatrixGroupImageBlockDiagPartStatement
import Definitions.hex_75.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_BlockDiagPartOfRatIdempotentOneAndMulOfTriangulaStatement
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRatLinearParamBlockDiagKernelStatement
import Definitions.hex_2e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DescendBlockDiagPartRatPolyOfFibreConstStatement
import Definitions.hex_e9.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsPolynomialSectionBlockDiagonalMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.IdempotentCornerSection
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S)
namespace GlobalTheory.ClassFin.IdempotentCornerSection
theorem _root_.solution (c : ι × ι → ι × ι → ℚ) (g : Matrix ι ι R) :
    φ.mapMatrix (linExt c g) = linExt c (φ.mapMatrix g) := by
  ext i j; simp [linExt, AlgHom.mapMatrix_apply, map_sum, -eq_ratCast]
end GlobalTheory.ClassFin.IdempotentCornerSection
