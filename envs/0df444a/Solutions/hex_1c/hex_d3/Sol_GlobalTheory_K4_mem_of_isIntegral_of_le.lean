-- Prove2me | solution 1 for GlobalTheory.K4.mem_of_isIntegral_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:08:19.732834+00:00
-- url     : https://prove2.me/submissions/31481169-21d3-4bac-b4f2-88c294a52552

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_47.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldPropertiesStatement
import Definitions.hex_4d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatioStatement
import Definitions.hex_5a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfMemInvMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
open GlobalTheory GlobalTheory.K4
namespace GlobalTheory.K4
theorem _root_.solution {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] (B : ValuationSubring Ω)
    (hB : ∀ p : R, algebraMap R Ω p ∈ B) {x : Ω} (hx : IsIntegral R x) : x ∈ B := by
  obtain ⟨p, hpm, hp⟩ := hx
  let φ : R →+* B := (algebraMap R Ω).codRestrict B hB
  have hcomp : (algebraMap B Ω).comp φ = algebraMap R Ω := by
    ext r
    rfl
  have hB' : IsIntegral B x := ⟨p.map φ, hpm.map φ, by rw [Polynomial.eval₂_map, hcomp]; exact hp⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := B) (K := Ω)).1 hB'
  rw [← hy]
  exact y.2
end GlobalTheory.K4
