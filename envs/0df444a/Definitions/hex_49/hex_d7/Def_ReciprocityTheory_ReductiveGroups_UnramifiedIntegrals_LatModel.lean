-- Prove2me | Definitions.hex_49.hex_d7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_LatModel
-- name    : ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_LatModel
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:12:05.107687+00:00
-- url     : https://prove2.me/theorems/49d72e3d-134e-40fa-a355-77088f863ad1
-- title:
--   Lat Model
-- statement:
--   Definitions and structural lemmas for Lat Model, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/UnramifiedIntegrals/LatModel.lean

import Mathlib
import Definitions.hex_26.hex_c8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ShortWIntModel
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
open Formalism.L2.Th1
structure LatModel (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (g2 g3 : ℂ_[l]) :
    Prop where
  eq2 : g2 = ι L.g₂
  eq3 : g3 = ι L.g₃
  n2 : ‖g2‖ ≤ 1
  n3 : ‖g3‖ ≤ 1
end ReciprocityTheory.ChartRestriction.L1


