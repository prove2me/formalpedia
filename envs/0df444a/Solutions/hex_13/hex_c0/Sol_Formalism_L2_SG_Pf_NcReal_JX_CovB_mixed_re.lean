-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.mixed_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:14:38.775274+00:00
-- url     : https://prove2.me/submissions/40ad8bc1-d25c-4dc8-ac52-ab1c5b2a9644

import Mathlib
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_89.hex_df.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_BoxFundT
import Definitions.hex_96.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MeasurablePinv
import Theorems.hex_4c.hex_7e.Thm_Formalism_L2_SG_Pf_NcReal_JX_CovB_psiP_embedding

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField NumberField.mixedEmbedding Formalism.BasicNotions
open scoped ENNReal Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (y : D.host.F) (v : InfinitePlace X.B.I.F) :
    (mixedEmbedding D.host.F y).1 ⟨psiP X v, IsTotallyReal.isReal _⟩ = reVHom X y v := by
  rw [mixedEmbedding_apply_isReal]
  show _ = (embS D (X.pl v) (y : D.host.E)).re
  rw [← psiP_embedding X v y, ← InfinitePlace.embedding_of_isReal_apply, Complex.ofReal_re]
end Formalism.L2.SG.Pf.NcReal.JX.CovB
