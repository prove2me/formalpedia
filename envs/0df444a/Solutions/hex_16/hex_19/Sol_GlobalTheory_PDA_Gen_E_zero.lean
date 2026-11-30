-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.E_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:31:08.203273+00:00
-- url     : https://prove2.me/submissions/3c8cde96-b61c-4707-877d-219b855b5c8c

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA PowerSeries
open GlobalTheory GlobalTheory.PDA GlobalTheory.PDA.Gen
variable {B : Type} [CommRing B]
variable {ι : Type} (x : ι → B) (g : ι → ℕ → B)
variable {x g}
namespace GlobalTheory.PDA.Gen
theorem _root_.solution : E g (0 : ι →₀ B) = 1 := Finsupp.prod_zero_index
end GlobalTheory.PDA.Gen
