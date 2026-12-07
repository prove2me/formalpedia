-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSplit.norm_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:43.611819+00:00
-- url     : https://prove2.me/submissions/fca2fa66-19a4-4053-90e6-daffc533e846

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_a8.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibilityStatement
import Definitions.hex_65.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_RationalUnitsHaarCharacterOneStatement
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
import Definitions.hex_2f.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissibleStatement
import Definitions.hex_22.hex_be.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDualStatement
import Definitions.hex_49.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SplitQuadraticAlgebraOrderStatement
import Definitions.hex_ca.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_SeesawThetaDualPair
import Theorems.hex_60.hex_f7.Thm_GlobalTheory_CompanionTheory_ThetaSplit_lmul_inc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSplit
variable {F : Type} [Field F] {E : Type} [Field E] [Algebra F E] (A : Type) [CommRing A] [Algebra F A]
namespace GlobalTheory.CompanionTheory.ThetaSplit
theorem _root_.solution [Module.Finite F E] (z : E) :
    Algebra.norm A ((1 : A) ⊗ₜ[F] z : A ⊗[F] E) = algebraMap F A (Algebra.norm F z) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, lmul_inc, LinearMap.det_baseChange]
end GlobalTheory.CompanionTheory.ThetaSplit
