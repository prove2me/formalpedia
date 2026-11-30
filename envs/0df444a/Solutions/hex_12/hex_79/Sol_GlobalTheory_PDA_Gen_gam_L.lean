-- Prove2me | solution 1 for GlobalTheory.PDA.Gen.gam_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:59:28.960783+00:00
-- url     : https://prove2.me/submissions/11d2d038-a0be-4fc7-a42b-63017173ca46

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_d0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPreDividedPowersOfGenerators
import Theorems.hex_2b.hex_4b.Thm_GlobalTheory_PDA_Gen_E_eq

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
    (hE : ∀ c : ι →₀ B, L x c = 0 → E g c = 1) (n : ℕ) (c : ι →₀ B) :
    gam x g n (L x c) = coeff n (E g c) := by
  have h : ∃ c', L x c' = L x c := ⟨c, rfl⟩
  unfold gam
  rw [dif_pos h, E_eq x g h0 hm hE h.choose_spec]
end GlobalTheory.PDA.Gen
