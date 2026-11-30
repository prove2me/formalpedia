-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.kernel_to_shift_quotient_isGraded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:10:22.611955+00:00
-- url     : https://prove2.me/submissions/800a1fce-61f3-4d9c-ab09-ef808ff089ea

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_10.hex_41.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityInSection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V2 Formalism.MainNotions.V.Pf.V2.Calc
open IsLocalRing Filter
open Formalism.MainNotions.V.Pf.V2.Calc.E7
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R) (F : GMod B R k) (s s' : R) (d d' : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E7
theorem _root_.solution : IsGrHom (F.ann s d) ((F.shift d).quot s') (phi3 F s s' d) :=
  fun _ x hx => ⟨x.1, hx, rfl⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E7
