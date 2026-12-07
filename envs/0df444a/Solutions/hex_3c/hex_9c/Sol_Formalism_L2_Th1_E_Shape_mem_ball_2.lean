-- Prove2me | solution 2 for Formalism.L2.Th1.E.Shape.mem_ball
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:03:31.61049+00:00
-- url     : https://prove2.me/submissions/fb7dbf80-694b-408d-9801-d89430f1972c

import Definitions.hex_5a.hex_20.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementT
import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_37.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SeriesSubgroup
import Definitions.hex_0f.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ConstantCoeffInvTDen
import Theorems.hex_a9.hex_03.Thm_Formalism_ELL_VeluIntegrality_mem_ball

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.Shape
theorem solution {K : Type} [NormedField K] [IsUltrametricDist K] {a : K} :
    a ∈ ball K ↔ ‖a‖ ≤ 1 := by 
  exact Iff.rfl
