-- Prove2me | solution 2 for Formalism.MainNotions.LemmaBAlt.Tev_C
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:43.871277+00:00
-- url     : https://prove2.me/submissions/052be7ed-65ae-48f4-ac3b-3242f21782e6

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_f9.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_JointTypeLatticeSaturated
import Definitions.hex_65.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSumOfParts
import Definitions.hex_69.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_IntegralJointTypeSum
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
variable {F : Type*} [Field F] {N m k : ℕ} (LL : Letters (Fin N)) (e : Fin m → Fin k) (dcd : Fin k → Option (Fin m))
theorem solution (y : Fin N × Fin k → F) (c : F) : Tev dcd y (C c) = C c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
