-- Prove2me | solution 1 for GlobalTheory.Harm.map_mem_rowHighest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:49:17.514144+00:00
-- url     : https://prove2.me/submissions/90c983d1-d12f-4b3b-975c-c64aac15b055

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Theorems.hex_c6.hex_8a.Thm_GlobalTheory_Harm_map_rowAdd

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
theorem _root_.solution (f : R →+* S) (hP : P ∈ rowHighest R c c') :
    MvPolynomial.map f P ∈ rowHighest S c c' := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_rowHighest_iff_rowAdd.1 hP
  refine mem_rowHighest_iff_rowAdd.2 ⟨h₁.map f, fun t r m hm => h₂ t r fun e => hm ?_,
    fun t r r' hr s => by rw [← map_intCast f, ← map_rowAdd, h₃ t r r' hr]⟩
  rw [coeff_map, e, map_zero]
end GlobalTheory.Harm
