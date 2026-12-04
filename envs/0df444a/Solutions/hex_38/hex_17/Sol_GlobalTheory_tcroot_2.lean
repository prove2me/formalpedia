-- Prove2me | solution 2 for GlobalTheory.tcroot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:52:59.462304+00:00
-- url     : https://prove2.me/submissions/06d7963c-afc7-49b4-8b6e-907a6f2550b0

import Mathlib
import Definitions.hex_01.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsTotallyComplexOfPrimitiveRootThreeLe
import Theorems.hex_2e.hex_e6.Thm_GlobalTheory_isTotallyComplex_of_primitiveRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (ζ : K) (m : ℕ), IsPrimitiveRoot ζ m → 3 ≤ m →
    NumberField.IsTotallyComplex K :=
  fun K _ _ ζ m hζ hm => isTotallyComplex_of_primitiveRoot K ζ m hζ hm
end GlobalTheory
