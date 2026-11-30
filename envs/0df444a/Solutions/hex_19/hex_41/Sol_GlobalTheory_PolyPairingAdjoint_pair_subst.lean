-- Prove2me | solution 1 for GlobalTheory.PolyPairingAdjoint.pair_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:52:26.127451+00:00
-- url     : https://prove2.me/submissions/8ee233d1-94c9-4859-bb2b-1c48a070ead4

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
import Theorems.hex_53.hex_23.Thm_GlobalTheory_PolyPairingAdjoint_pair_add_left
import Theorems.hex_2c.hex_0e.Thm_GlobalTheory_PolyPairingAdjoint_pair_C_mul_left
import Theorems.hex_a3.hex_77.Thm_GlobalTheory_PolyPairingAdjoint_pair_C_mul_right
import Theorems.hex_81.hex_f0.Thm_GlobalTheory_PolyPairingAdjoint_pair_sum_right
import Theorems.hex_5f.hex_19.Thm_GlobalTheory_PolyPairingAdjoint_pair_sum_left
import Theorems.hex_3a.hex_84.Thm_GlobalTheory_PolyPairingAdjoint_pair_C_left
import Theorems.hex_d3.hex_5a.Thm_GlobalTheory_PolyPairingAdjoint_pair_mul_X
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_PolyPairingAdjoint_subst_X
import Theorems.hex_19.hex_d5.Thm_GlobalTheory_PolyPairingAdjoint_subst_C
import Theorems.hex_3a.hex_3b.Thm_GlobalTheory_PolyPairingAdjoint_constantCoeff_subst
import Theorems.hex_18.hex_03.Thm_GlobalTheory_PolyPairingAdjoint_pderiv_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh
noncomputable section
open GlobalTheory GlobalTheory.PolyPairingAdjoint
open MvPolynomial Finset
variable {R : Type*} [CommRing R] {κ : Type*}
variable [Fintype κ]
namespace GlobalTheory.PolyPairingAdjoint
theorem _root_.solution (g : κ → κ → R) (P Q : MvPolynomial κ R) :
    pair P (subst g Q) = pair (subst (fun i j => g j i) P) Q := by
  induction P using MvPolynomial.induction_on generalizing Q with
  | C a => rw [subst_C, pair_C_left, pair_C_left, constantCoeff_subst]
  | add p q hp hq => rw [map_add, pair_add_left, pair_add_left, hp, hq]
  | mul_X p k hp =>
    rw [pair_mul_X, pderiv_subst, pair_sum_right, map_mul, subst_X, Finset.mul_sum, pair_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [pair_C_mul_right, hp, mul_left_comm, pair_C_mul_left, pair_mul_X]
end GlobalTheory.PolyPairingAdjoint
