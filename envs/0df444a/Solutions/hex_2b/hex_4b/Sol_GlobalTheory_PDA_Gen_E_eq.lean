-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.E_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:43:56.220261+00:00
-- url     : https://prove2.me/submissions/92c442aa-9f71-447a-af57-776cdcd99824

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_72.hex_b6.Thm_GlobalTheory_PDA_Gen_L_sub
import Theorems.hex_42.hex_a2.Thm_GlobalTheory_PDA_Gen_E_add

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
variable (x g)
namespace GlobalTheory.PDA.Gen
theorem _root_.solution (h0 : ∀ i, g i 0 = 1) (hm : ∀ i m n, g i m * g i n = ((m + n).choose m : B) * g i (m + n))
    (hE : ∀ c : ι →₀ B, L x c = 0 → E g c = 1) {c c' : ι →₀ B} (h : L x c = L x c') :
    E g c = E g c' := by
  calc E g c = E g ((c - c') + c') := by rw [sub_add_cancel]
    _ = E g c' := by rw [E_add h0 hm, hE _ (by rw [L_sub, h, sub_self]), one_mul]
end GlobalTheory.PDA.Gen
