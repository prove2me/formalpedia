-- Prove2me | solution 1 for GroundTheory.ProfCoh.charP_end_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:45:54.783045+00:00
-- url     : https://prove2.me/submissions/cd8fd0a6-658c-4561-aa0e-b90f99fa5e46

import Mathlib
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_01.hex_80.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains_LongExactSequence
import Definitions.hex_d8.hex_61.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_MainCoind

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
theorem _root_.solution [Nontrivial A] {p : ℕ} [hp : Fact p.Prime] (h : ∀ a : A, p • a = 0) :
    CharP (Module.End k A) p := by
  refine ⟨fun n => ⟨fun hn => ?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have h1 : n • a = 0 := by
      have := LinearMap.congr_fun hn a
      rwa [Module.End.natCast_apply, LinearMap.zero_apply] at this
    have hord : addOrderOf a = p := by
      rcases (Nat.dvd_prime hp.out).1 (addOrderOf_dvd_of_nsmul_eq_zero (h a)) with h' | h'
      · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h') ha
      · exact h'
    rw [← hord]
    exact addOrderOf_dvd_of_nsmul_eq_zero h1
  · refine LinearMap.ext fun a => ?_
    rw [Module.End.natCast_apply, LinearMap.zero_apply, hc, mul_comm, mul_nsmul, h]
end GroundTheory.ProfCoh
