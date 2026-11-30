-- Prove2me | solution 1 for GroundTheory.ProfCoh.sub_one_pow_prime_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:07:02.952536+00:00
-- url     : https://prove2.me/submissions/de036cec-e05f-4e56-9287-fe4c6b0ffaf3

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind
import Theorems.hex_8c.hex_64.Thm_GroundTheory_ProfCoh_sub_one_pow_prime_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable {A : Type*} [AddCommGroup A] [Module k A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} [Fact p.Prime] (h : ∀ a : A, p • a = 0)
    (R : Module.End k A) (a : ℕ) (hR : R ^ (p ^ a) = 1) : (R - 1) ^ (p ^ a) = 0 := by
  rw [sub_one_pow_prime_pow h R a, hR, sub_self]
end GroundTheory.ProfCoh
