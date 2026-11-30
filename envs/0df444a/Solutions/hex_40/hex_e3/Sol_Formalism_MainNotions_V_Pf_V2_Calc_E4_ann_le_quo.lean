-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.E4.ann_le_quo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:07:16.889452+00:00
-- url     : https://prove2.me/submissions/c75a5c03-42e8-42c6-92c5-e60663055f14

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
namespace Formalism.MainNotions.V.Pf.V2.Calc.E4
theorem _root_.solution (F : GMod B R k) (N : Submodule R F.M) : F.Ann ≤ (F.quo N).Ann := by
  intro a ha
  refine Module.mem_annihilator.mpr fun x => ?_
  have hx : ∀ x : F.M ⧸ N, a • x = 0 := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Module.mem_annihilator.mp ha y, Submodule.Quotient.mk_zero]
  exact hx x
end Formalism.MainNotions.V.Pf.V2.Calc.E4
