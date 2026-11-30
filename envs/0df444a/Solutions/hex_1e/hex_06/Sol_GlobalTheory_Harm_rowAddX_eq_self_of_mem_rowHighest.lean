-- Prove2me | solution 1 for GlobalTheory.Harm.rowAddX_eq_self_of_mem_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:06:17.062088+00:00
-- url     : https://prove2.me/submissions/c8454d59-f476-4d62-9d68-f6d87987e020

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_95.hex_56.Thm_GlobalTheory_Harm_mem_rowHighest_iff_of_charZero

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
variable {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ} {P : Poly R T p q κ}
namespace GlobalTheory.Harm
theorem _root_.solution [IsDomain R] [CharZero R] (hP : P ∈ rowHighest R c c')
    (t : T) {a b : Fin p} (hab : a < b) (s : R) : rowAddX t a b s P = P :=
  (mem_rowHighest_iff_of_charZero.1 hP).2.2.2.1 t a b hab s
end GlobalTheory.Harm
