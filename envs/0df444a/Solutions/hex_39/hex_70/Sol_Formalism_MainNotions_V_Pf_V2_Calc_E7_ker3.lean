-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.ker3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:10:07.459704+00:00
-- url     : https://prove2.me/submissions/0b8ba1b6-dff2-4400-b9cd-ef3e67842d65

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
theorem _root_.solution (y : (F.ann s d).M) :
    phi3 F s s' d y = 0 ↔ y ∈ LinearMap.range (phi2 F s s' d d') := by
  constructor
  · intro h
    have h' : y.1 ∈ LinearMap.range (LinearMap.lsmul R F.M s') :=
      (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨x, hx⟩ := h'
    have hx' : s' • x = y.1 := hx
    have hy : s • y.1 = 0 := y.2
    refine ⟨⟨x, ?_⟩, Subtype.ext hx'⟩
    show (s * s') • x = 0
    rw [mul_smul, hx', hy]
  · rintro ⟨x, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x.1, rfl⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E7
