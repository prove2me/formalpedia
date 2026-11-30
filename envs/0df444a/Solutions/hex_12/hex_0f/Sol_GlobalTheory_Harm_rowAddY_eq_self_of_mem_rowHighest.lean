-- Prove2me | solution 1 for GlobalTheory.Harm.rowAddY_eq_self_of_mem_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:17:05.106552+00:00
-- url     : https://prove2.me/submissions/6046342a-d520-418c-8d73-65cab24ce305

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
    (t : T) {a b : Fin q} (hab : a < b) (s : R) : rowAddY t a b s P = P :=
  (mem_rowHighest_iff_of_charZero.1 hP).2.2.2.2 t a b hab s
end GlobalTheory.Harm
