-- Prove2me | solution 1 for Matrix.IsHermitian.eq_sum_eigenvalues_smul_rankOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:52:21.171741+00:00
-- url     : https://prove2.me/submissions/d8214b09-6259-4395-9ffa-b3ffe4056ce5

module
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Theorems.hex_b4.hex_65.Thm_Gleason_sum_rankOne_orthonormalBasis


set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
namespace _root_.Matrix.IsHermitian
theorem _root_.solution {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    A = ∑ i, hA.eigenvalues i • rankOne (hA.eigenvectorBasis i) := by
  calc A = A * ∑ i, rankOne (hA.eigenvectorBasis i) := by
        rw [sum_rankOne_orthonormalBasis, Matrix.mul_one]
    _ = ∑ i, hA.eigenvalues i • rankOne (hA.eigenvectorBasis i) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [rankOne, mul_vecMulVec, hA.mulVec_eigenvectorBasis, smul_vecMulVec]
end _root_.Matrix.IsHermitian
end Gleason
