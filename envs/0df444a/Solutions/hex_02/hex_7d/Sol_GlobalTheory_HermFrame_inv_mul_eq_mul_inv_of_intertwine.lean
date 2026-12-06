-- Prove2me | solution 1 for GlobalTheory.HermFrame.inv_mul_eq_mul_inv_of_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:04:47.300713+00:00
-- url     : https://prove2.me/submissions/4b50ca0e-d018-40be-a85d-e3afc1f770d2

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_68.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompat
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.HermFrame
open Matrix
variable {m m' t l n : Type} [Fintype m] [Fintype m'] [Fintype t] [Fintype l]
  [DecidableEq m] [DecidableEq m'] [DecidableEq t] [DecidableEq l]
namespace GlobalTheory.HermFrame
theorem _root_.solution {A : Matrix m m ℂ} {A' : Matrix m' m' ℂ}
    {J : Matrix m m' ℂ} (hJ : Jᴴ * J = 1) (h : A * J = J * A') (hA : IsUnit A.det) :
    A⁻¹ * J = J * A'⁻¹ := by
  have hl : (Jᴴ * A⁻¹ * J) * A' = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← h, ← Matrix.mul_assoc A⁻¹,
      nonsing_inv_mul _ hA, Matrix.one_mul, hJ]
  have hu : A' * A'⁻¹ = 1 := mul_nonsing_inv _ (isUnit_det_of_left_inverse hl)
  calc A⁻¹ * J = A⁻¹ * (J * (A' * A'⁻¹)) := by rw [hu, Matrix.mul_one]
    _ = A⁻¹ * (A * J * A'⁻¹) := by rw [h, Matrix.mul_assoc]
    _ = J * A'⁻¹ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc A⁻¹, nonsing_inv_mul _ hA, Matrix.one_mul]
end GlobalTheory.HermFrame
