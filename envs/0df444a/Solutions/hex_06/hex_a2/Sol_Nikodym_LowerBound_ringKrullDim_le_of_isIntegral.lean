-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_le_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:21:30.163234+00:00
-- url     : https://prove2.me/submissions/7f26a793-3dc7-489b-8020-cd293247a551

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_17.hex_ef.Thm_Nikodym_LowerBound_primeSpectrum_comap_strictMono_of_isIntegral

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
namespace Nikodym.LowerBound
theorem _root_.solution [Algebra.IsIntegral R S] :
    ringKrullDim S ≤ ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ primeSpectrum_comap_strictMono_of_isIntegral
end Nikodym.LowerBound
