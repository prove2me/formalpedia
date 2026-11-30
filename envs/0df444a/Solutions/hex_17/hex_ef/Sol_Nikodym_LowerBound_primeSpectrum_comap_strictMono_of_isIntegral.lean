-- Prove2me | solution 1 for Nikodym.LowerBound.primeSpectrum_comap_strictMono_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:14:20.368077+00:00
-- url     : https://prove2.me/submissions/c5258b92-10df-43c4-b40e-668420255203

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace Nikodym.LowerBound
theorem _root_.solution [Algebra.IsIntegral R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro P Q hPQ
  rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hPQ ⊢
  exact Ideal.IsIntegral.comap_lt_comap hPQ
end Nikodym.LowerBound
