-- Prove2me | solution 1 for Nikodym.LowerBound.finite_of_pow_idealOfVars_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:38:55.491846+00:00
-- url     : https://prove2.me/submissions/1d64d6be-54a0-45a5-9aaf-c40505e6eb6b

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_7c.hex_7b.Thm_P2M_Nikodym_LowerBound_finite_of_pow_idealOfVars_le__3b0dc52104ee

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) :
    letI : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
      (MvPolynomial.aeval (R := K) fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom.toAlgebra
    Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := by
  letI : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
    (MvPolynomial.aeval (R := K) fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom.toAlgebra
  exact finite_of_pow_idealOfVars_le' hJh hy hN (RingHom.algebraMap_toAlgebra _)
end Nikodym.LowerBound
