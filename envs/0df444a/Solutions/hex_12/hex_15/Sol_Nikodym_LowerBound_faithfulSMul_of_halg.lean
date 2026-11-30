-- Prove2me | solution 1 for Nikodym.LowerBound.faithfulSMul_of_halg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:18:52.655792+00:00
-- url     : https://prove2.me/submissions/76bb7721-7558-4df7-bb75-f624e528e4e5

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_15.hex_74.Thm_Nikodym_LowerBound_algebraMap_injective_of_halg

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J)) :
    FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap_injective_of_halg halg hinj)
end Nikodym.LowerBound
