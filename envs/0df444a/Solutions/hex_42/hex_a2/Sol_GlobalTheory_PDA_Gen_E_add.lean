-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.E_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:33:28.578022+00:00
-- url     : https://prove2.me/submissions/54744034-d24a-4c70-a766-3417037487b7

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_3a.hex_f2.Thm_GlobalTheory_PDA_Gen_ser_zero
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_PDA_Gen_ser_add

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
theorem _root_.solution (h0 : ∀ i, g i 0 = 1) (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n))
    (c c' : ι →₀ B) : E g (c + c') = E g c * E g c' :=
  Finsupp.prod_add_index' (fun i ↦ ser_zero (h0 i)) (fun i a b ↦ ser_add (hm i) a b)
end GlobalTheory.PDA.Gen
