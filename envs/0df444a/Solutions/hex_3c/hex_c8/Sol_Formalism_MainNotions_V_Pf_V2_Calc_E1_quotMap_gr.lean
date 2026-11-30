-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E1.quotMap_gr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:09:49.493291+00:00
-- url     : https://prove2.me/submissions/4e4bbbfe-3899-4a8d-8d39-c9bd8539e6c2

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_37.hex_c5.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerAdditivityExactSequence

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
open Formalism.MainNotions.V.Pf.V2.Calc.E1
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution {G H : GMod B R k} (φ : G.M →ₗ[R] H.M)
    (hφ : ∀ m, ∀ x ∈ G.gr m, φ x ∈ H.gr m) (s : R) :
    ∀ m, ∀ x ∈ (G.quot s).gr m, quotMap φ s x ∈ (H.quot s).gr m := by
  rintro m _ ⟨x, hx, rfl⟩
  exact ⟨φ x, hφ m x hx, rfl⟩
end Formalism.MainNotions.V.Pf.V2.Calc.E1
