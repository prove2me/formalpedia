-- Prove2me | solution 1 for Nikodym.LowerBound.algebraMap_eq_mk_aeval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:12:17.469129+00:00
-- url     : https://prove2.me/submissions/727a093a-8e5d-4d46-92ba-5bbb30a164af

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
    (p : MvPolynomial (Fin s) K) :
    algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) p =
      Ideal.Quotient.mk J (MvPolynomial.aeval y p) := by
  rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← Ideal.Quotient.mkₐ_eq_mk K,
    ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
end Nikodym.LowerBound
