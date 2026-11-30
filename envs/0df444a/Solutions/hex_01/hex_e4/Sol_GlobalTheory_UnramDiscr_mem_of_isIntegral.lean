-- Prove2me | solution 1 for GlobalTheory.UnramDiscr.mem_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:42:46.197344+00:00
-- url     : https://prove2.me/submissions/42985079-c55a-4d66-a293-79668df34e7e

import Mathlib
import Definitions.hex_03.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_ScaledValuations_ValuationApplyLtOneIff
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IneLeFixingSubgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.UnramDiscr
open NumberField IsDedekindDomain
namespace GlobalTheory.UnramDiscr
namespace _root_.GlobalTheory.UnramDiscr
theorem _root_.solution {Ω : Type*} [Field Ω] (A : ValuationSubring Ω)
    {x : Ω} (hx : IsIntegral ℤ x) : x ∈ A := by
  have h : IsIntegral A x := hx.tower_top
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact y.2
end _root_.GlobalTheory.UnramDiscr
end GlobalTheory.UnramDiscr
