-- Prove2me | solution 1 for Nikodym.LowerBound.pos_of_basis_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:00:31.920831+00:00
-- url     : https://prove2.me/submissions/b08f0f90-65cc-4bd7-bcd3-ca1f67953c9a

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra
omit [IsDomain S]
namespace Nikodym.LowerBound
theorem _root_.solution {Δ : ℕ}
    (b : Module.Basis (Fin Δ) (FractionRing S) (FractionRing R)) : 0 < Δ :=
  (b.index_nonempty.some).pos
end Nikodym.LowerBound
