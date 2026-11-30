-- Prove2me | solution 1 for Nikodym.LowerBound.algebraMap_injective_of_halg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:00:41.208198+00:00
-- url     : https://prove2.me/submissions/cb0fc2cb-ed46-4824-b7c3-170b93813fc2

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber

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
    Function.Injective (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)) := by
  rw [halg]
  exact hinj
end Nikodym.LowerBound
