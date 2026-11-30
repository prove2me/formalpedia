-- Prove2me | solution 1 for Nikodym.LowerBound.algebraMap_det_eq_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:16:01.245256+00:00
-- url     : https://prove2.me/submissions/30f4a1a3-536a-4916-9433-ccdcdaeaeea0

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S R : Type*} [CommRing S] [CommRing R] [Algebra S R]
  [Algebra (FractionRing S) (FractionRing R)] [IsScalarTower S (FractionRing S) (FractionRing R)]
namespace Nikodym.LowerBound
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → R}
    (b : Module.Basis ι (FractionRing S) (FractionRing R))
    (hb : ∀ i, b i = algebraMap R (FractionRing R) (r i)) {u : R} {A : Matrix ι ι S}
    (hA : ∀ j, u * r j = ∑ i, A i j • r i) :
    algebraMap S (FractionRing S) A.det =
      Algebra.norm (FractionRing S) (algebraMap R (FractionRing R) u) := by
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det]
  congr 1
  ext i j
  have key : algebraMap R (FractionRing R) u * b j =
      ∑ i', algebraMap S (FractionRing S) (A i' j) • b i' := by
    rw [hb, ← map_mul, hA, map_sum]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [hb, Algebra.smul_def, map_mul, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply S R (FractionRing R),
      IsScalarTower.algebraMap_apply S (FractionRing S) (FractionRing R)]
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, key,
    Module.Basis.repr_sum_self]
end Nikodym.LowerBound
