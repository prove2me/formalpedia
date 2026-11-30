-- Prove2me | solution 1 for Formalism.MainNotions.V.Pf.V2.Calc.shift_isGr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:11:55.569142+00:00
-- url     : https://prove2.me/submissions/9eec2111-be79-4e0a-87d9-b272314ca53a

import Definitions.hex_94.hex_5f.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_EulerVanishingBelowDimension
import Definitions.hex_49.hex_ea.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_QuotientShiftIrreducible_NoetherianQuotientCalc_RuleGr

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
open DirectSum
variable {k : ℕ} {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  (𝒜 : Deg k → Submodule B R) [GradedAlgebra 𝒜] {F : GMod B R k}
omit [GradedAlgebra 𝒜]
namespace Formalism.MainNotions.V.Pf.V2.Calc
theorem _root_.solution (hF : F.IsGr 𝒜) (d : Deg k) : (F.shift d).IsGr 𝒜 := by
  refine ⟨?_, ?_, hF.fin⟩
  · intro d' m a x ha hx
    have := hF.smul_mem ha (show x ∈ F.gr (m - d) from hx)
    rw [← add_sub_assoc] at this
    exact this
  · have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top F.gr).1 hF.internal
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (fun m => F.gr (m - d))).2 ⟨?_, ?_⟩
    · exact h.1.comp (f := fun m : Deg k => m - d) sub_left_injective
    · rw [← h.2]
      exact (Equiv.subRight d).iSup_comp (g := F.gr)
end Formalism.MainNotions.V.Pf.V2.Calc
