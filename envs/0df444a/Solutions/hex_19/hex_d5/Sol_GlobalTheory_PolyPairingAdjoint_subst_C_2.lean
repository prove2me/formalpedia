-- Prove2me | solution 2 for GlobalTheory.PolyPairingAdjoint.subst_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:22.96694+00:00
-- url     : https://prove2.me/submissions/92c9ec4d-d05c-4f47-876b-8528fad1e025

import Mathlib
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
import Definitions.hex_05.hex_da.Def_ReciprocityTheory_DualLattices_VEqZeroOfPowEqOne
import Definitions.hex_04.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuation
import Definitions.hex_0a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ConstantCoeffSubst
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
theorem solution (g : κ → κ → R) (c : R) : subst g (C c) = C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
