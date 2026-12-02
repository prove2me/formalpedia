-- Prove2me | solution 2 for Formalism.MainNotions.V.Pf.V2.Calc.E1.ann_le_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:42:48.751924+00:00
-- url     : https://prove2.me/submissions/01053293-d900-4e7f-ba36-73398ffc9e77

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
variable {F' F F'' : GMod B R k} (S : SES F' F F'') (s : R) (d : Deg k)
namespace Formalism.MainNotions.V.Pf.V2.Calc.E1
theorem _root_.solution (G : GMod B R k) : G.Ann ≤ (G.quot s).Ann := by
  intro a ha
  rw [GMod.Ann, Module.mem_annihilator] at ha ⊢
  intro x
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  show (a • (LinearMap.range (LinearMap.lsmul R G.M s)).mkQ y :
    G.M ⧸ LinearMap.range (LinearMap.lsmul R G.M s)) = 0
  rw [← map_smul, ha, map_zero]
end Formalism.MainNotions.V.Pf.V2.Calc.E1
