-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.GSDatum.val_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:52:32.512318+00:00
-- url     : https://prove2.me/submissions/8e0c2208-1e76-42ef-91a8-a94fe8af4afd

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_6c.hex_cf.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickValBasic
import Theorems.hex_d5.hex_ec.Thm_DiscreteGroups_sglob_Stick_associated_prime_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.Stick
open IsDedekindDomain
open DiscreteGroups.sglob.Stick.GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
  (D : GSDatum p f k A Q)
namespace DiscreteGroups.sglob.Stick.GSDatum
theorem _root_.solution : Q.intValuation (p : A) = Q.intValuation (D.ζ - 1) ^ (p - 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨u, hu⟩ := (associated_prime_pow hp D.prim)
  have h1 : Q.intValuation (u : A) = 1 := by
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro h
    exact Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)
  rw [← map_pow, ← hu, map_mul, h1, mul_one]
end DiscreteGroups.sglob.Stick.GSDatum
