-- Prove2me | solution 1 for Nikodym.LowerBound.algebraMap_C_eq_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:23:24.833558+00:00
-- url     : https://prove2.me/submissions/0752552d-6f45-4394-a5f4-ed4818673368

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
namespace Nikodym.LowerBound
theorem _root_.solution [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) (a : K) :
    algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) (C a) =
      Ideal.Quotient.mk J (C a) := by
  rw [halg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, ← Ideal.Quotient.mk_algebraMap,
    MvPolynomial.algebraMap_eq]
end Nikodym.LowerBound
