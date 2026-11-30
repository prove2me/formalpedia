-- Prove2me | solution 1 for GlobalTheory.ReducedInvolutionNormClass.numberField_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:47:37.939255+00:00
-- url     : https://prove2.me/submissions/e7d9e0b3-436a-4943-bca1-a6c9e29741d4

import Mathlib
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormClassFiniteOfReducedRatAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory
open GlobalTheory.ReducedInvolutionNormClass
variable {E : Type} [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]
namespace GlobalTheory.ReducedInvolutionNormClass
theorem _root_.solution (I : Ideal E) [I.IsMaximal] :
    @NumberField (E ⧸ I) (Ideal.Quotient.field I) := by
  letI := Ideal.Quotient.field I
  have hfin : Module.Finite ℚ (E ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℚ I).toLinearMap Ideal.Quotient.mk_surjective
  haveI : CharZero (E ⧸ I) := charZero_of_injective_ringHom (algebraMap ℚ (E ⧸ I)).injective
  exact @NumberField.mk _ _ _ (by
    convert hfin
    exact congrArg (fun A : Algebra ℚ (E ⧸ I) => A.toModule) (Subsingleton.elim _ (Ideal.Quotient.algebra ℚ)))
end GlobalTheory.ReducedInvolutionNormClass
