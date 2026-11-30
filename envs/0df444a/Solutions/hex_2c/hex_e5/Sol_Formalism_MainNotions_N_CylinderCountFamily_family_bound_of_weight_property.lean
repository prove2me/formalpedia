-- Prove2me | solution 1 for Formalism.MainNotions.N.CylinderCountFamily.family_bound_of_weight_property
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:19:17.258928+00:00
-- url     : https://prove2.me/submissions/035537f6-6af6-4f7f-ac68-70b8cb623989

import Definitions.hex_e6.hex_79.Def_Formalism_SharpRestriction_LevelLetterCocycles_FamilyStatementsLocal
import Definitions.hex_05.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalShareBounds
import Definitions.hex_c7.hex_2a.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_SqfCounts
import Definitions.hex_00.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_CylinderCountFamily
import Theorems.hex_05.hex_60.Thm_Formalism_MainNotions_N_CylinderCountFamily_family_bound_of_uniform_local
import Theorems.hex_d2.hex_5c.Thm_Formalism_MainNotions_N_CylinderCountFamily_locU_of_propW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.CylinderCountFamily
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Formalism.MainNotions.FamilyNumericLemmas Filter Topology Polynomial
namespace Formalism.MainNotions.N.CylinderCountFamily
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (J : ∀ x, Fm.Ix x → Type) (Dall Dgood : ∀ x i, J x i → ℕ)
    (A : ∀ x (i : Fm.Ix x) (ι : J x i), AllRowsAt (Fm.D x i) (Dall x i ι) (Dgood x i ι))
    (x₃ : ℝ) (hW : ∀ x ≥ x₃, ∀ i : Fm.Ix x, Formalism.MainNotions.N.LocalShareBounds.PropW (Fm.D x i)) : FamilyDeficitTheorem Fm J Dall Dgood A := family_bound_of_uniform_local Fm J Dall Dgood A (locU_of_propW Fm J A x₃ hW)
end Formalism.MainNotions.N.CylinderCountFamily
