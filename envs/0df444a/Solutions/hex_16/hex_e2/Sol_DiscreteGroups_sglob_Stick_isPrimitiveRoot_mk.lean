-- Prove2me | solution 1 for DiscreteGroups.sglob.Stick.isPrimitiveRoot_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:52:14.346197+00:00
-- url     : https://prove2.me/submissions/4b1463aa-6a0a-46a0-8426-03d1f6cec33f

import Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
import Definitions.hex_ac.hex_2c.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickTeich
import Theorems.hex_15.hex_75.Thm_DiscreteGroups_sglob_Stick_eq_of_pow_eq_one_of_mk_eq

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
open NumberField IsDedekindDomain nonZeroDivisors
universe u
namespace DiscreteGroups.sglob.Stick
theorem _root_.solution {A : Type*} [CommRing A] [IsDomain A] (P : Ideal A) {n : ℕ}
    (hn : (n : A) ∉ P) {μ : A} (hμ : IsPrimitiveRoot μ n) :
    IsPrimitiveRoot (Ideal.Quotient.mk P μ) n := by
  refine ⟨by rw [← map_pow, hμ.pow_eq_one, map_one], fun l hl => ?_⟩
  apply hμ.dvd_of_pow_eq_one
  refine eq_of_pow_eq_one_of_mk_eq P hn ?_ (one_pow n) (by rw [map_pow, hl, map_one])
  rw [← pow_mul, mul_comm, pow_mul, hμ.pow_eq_one, one_pow]
end DiscreteGroups.sglob.Stick
