-- Prove2me | solution 2 for GlobalTheory.Harm.rowAddY_eq_rowAdd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:11:21.172215+00:00
-- url     : https://prove2.me/submissions/f56755d2-1406-43fc-beb4-bea56342ea50

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
variable [Fintype κ]
theorem solution (t : T) (a b : Fin q) (s : R) :
    (rowAddY t a b s : Poly R T p q κ →ₐ[R] _) = rowAdd t (Sum.inr a) (Sum.inr b) s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
