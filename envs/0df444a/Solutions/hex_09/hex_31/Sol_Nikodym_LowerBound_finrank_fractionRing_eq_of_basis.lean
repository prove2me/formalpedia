-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_fractionRing_eq_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:26:04.714964+00:00
-- url     : https://prove2.me/submissions/da5b0c3a-6b9e-4e95-ad7c-4ef282ac7975

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution {Δ : ℕ}
    (b : Module.Basis (Fin Δ) (FractionRing S) (FractionRing R)) :
    Module.finrank (FractionRing S) (FractionRing R) = Δ := by
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
end Nikodym.LowerBound
