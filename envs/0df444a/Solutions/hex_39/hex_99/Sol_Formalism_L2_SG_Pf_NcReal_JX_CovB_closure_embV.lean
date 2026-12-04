-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.CovB.closure_embV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:44:44.907021+00:00
-- url     : https://prove2.me/submissions/8b93ba09-91d5-415c-ac0e-a1eb2d8b6fca

import Mathlib
import Definitions.hex_8e.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXCC
import Definitions.hex_d3.hex_4b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateWords
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_dc.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MeasurablePhiInv
import Definitions.hex_d9.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_EmbVHomInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.CovB
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.Pf.NcReal.JX.CovB
theorem _root_.solution (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) :
    AddSubgroup.closure (embV X '' (I : Set D.host.E)) =
      ((I : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup).map (embVHom X) := by
  have e : embV X '' (I : Set D.host.E) =
      embVHom X '' (((I : Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup : AddSubgroup D.host.E) : Set D.host.E) := rfl
  rw [e]
  rw [← AddMonoidHom.map_closure, AddSubgroup.closure_eq]
end Formalism.L2.SG.Pf.NcReal.JX.CovB
