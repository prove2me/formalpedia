-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E7.quotient_to_product_quotient_isGraded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:10:57.923111+00:00
-- url     : https://prove2.me/submissions/61dd5bf9-410b-42b1-8e9a-f929d53f584d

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
theorem _root_.solution (hF : F.IsGr 𝒜) (hs : s ∈ 𝒜 d) :
    IsGrHom ((F.shift d).quot s') (F.quot (s * s')) (phi4 F s s' d) := by
  rintro m _ ⟨x, hx, rfl⟩
  have hx' : x ∈ F.gr (m - d) := hx
  have h := hF.smul_mem hs hx'
  rw [show d + (m - d) = m by abel] at h
  exact ⟨s • x, h, rfl⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E7
