-- Prove2me | solution 1 for GlobalTheory.PolyPairingAdjoint.constantCoeff_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:45.053334+00:00
-- url     : https://prove2.me/submissions/7321bb73-3d75-4d2e-9316-080158d1fcd1

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_PolyPairingAdjoint_subst_X
import Theorems.hex_19.hex_d5.Thm_GlobalTheory_PolyPairingAdjoint_subst_C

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
theorem _root_.solution (g : κ → κ → R) (Q : MvPolynomial κ R) :
    constantCoeff (subst g Q) = constantCoeff Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [subst_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [subst_X]
end GlobalTheory.PolyPairingAdjoint
