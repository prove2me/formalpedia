-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.costly_used
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:28:03.832648+00:00
-- url     : https://prove2.me/submissions/9a2f5eaa-d056-4ec9-8aa8-436002893e02

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (i : Fin N) (h : IsCostly mu c i) :
    IsUsed mu c i := by
  unfold IsUsed; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
end Formalism.MainNotions.LemmaBAlt
