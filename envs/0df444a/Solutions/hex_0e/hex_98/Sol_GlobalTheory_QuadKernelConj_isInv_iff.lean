-- Prove2me | solution 1 for GlobalTheory.QuadKernelConj.isInv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:50:36.770575+00:00
-- url     : https://prove2.me/submissions/1cab5f93-3a6a-49ce-978a-eb266e41b0bf

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_a8.hex_ea.Def_GroundTheory_GlobalFields_Artin_LogCharpoly
import Definitions.hex_90.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEq
import Theorems.hex_46.hex_50.Thm_GlobalTheory_QuadKernelConj_tr_le_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.QuadKernelConj
variable {Γ k : Type} [Group Γ] [Field k] {n : ℕ}
namespace GlobalTheory.QuadKernelConj
theorem _root_.solution (ρ : Γ →* GL (Fin n) k) (U : Submodule k (Fin n → k)) :
    IsInv ρ U ↔ ∀ g, tr ρ g U ≤ U :=
  forall_congr' fun g => (tr_le_iff ρ g U).symm
end GlobalTheory.QuadKernelConj
