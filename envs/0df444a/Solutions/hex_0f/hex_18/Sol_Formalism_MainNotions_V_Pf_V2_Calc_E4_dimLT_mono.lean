-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.dimLT_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:07:15.528936+00:00
-- url     : https://prove2.me/submissions/c46c8bde-43d3-462d-b6e9-46b01bbf2970

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_26.hex_b6.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_VanishingBelowDimensionRule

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
open Formalism.MainNotions.V.Pf.V2.Calc.E4
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
variable (𝒜 : Deg k → Submodule B R)
variable [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution {p : ℕ} {J J' : Ideal R} (h : J ≤ J') (hD : DimLT 𝒜 p J) : DimLT 𝒜 p J' := by
  cases p with
  | zero => exact fun 𝔮 hq hJ => hD 𝔮 hq (h.trans hJ)
  | succ p => exact fun 𝔮 hq hJ => hD 𝔮 hq (h.trans hJ)
end Formalism.MainNotions.V.Pf.V2.Calc.E4
