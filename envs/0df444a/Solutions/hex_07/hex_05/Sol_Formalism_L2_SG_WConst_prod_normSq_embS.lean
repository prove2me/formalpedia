-- Prove2me | solution 1 for Formalism.L2.SG.WConst.prod_normSq_embS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:28:24.133151+00:00
-- url     : https://prove2.me/submissions/e65c6f84-0714-4d3e-b89c-5eafa0f8c285

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_53.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportProposition
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_2c.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_WeightConstA
import Theorems.hex_a1.hex_af.Thm_Formalism_MainNotions_InterlacingSignCuts_host_totallyComplex
import Theorems.hex_d7.hex_b6.Thm_Formalism_MainNotions_InterlacingSignCuts_plOf_apply
import Theorems.hex_40.hex_b0.Thm_Formalism_MainNotions_InterlacingSignCuts_prod_places


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.WConst
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.RealObj Formalism.MainNotions.S.LocalSplitGroups
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.WConst
theorem _root_.solution (D : D7) (x : D.host.E) :
    ∏ τ : D.what₂.Tau, ‖Formalism.MainNotions.S.embS D τ x‖ ^ 2 = ((|Algebra.norm ℚ x| : ℚ) : ℝ) := by
  have := Formalism.MainNotions.InterlacingSignCuts.host_totallyComplex D
  have h := InfinitePlace.prod_eq_abs_norm x
  rw [Formalism.MainNotions.InterlacingSignCuts.prod_places D] at h
  rw [← h]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [InfinitePlace.mult_isComplex ⟨_, IsTotallyComplex.isComplex _⟩, Formalism.MainNotions.InterlacingSignCuts.plOf_apply]
  rfl
end Formalism.L2.SG.WConst
