-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AlTieLG.thetaAt_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:02.909074+00:00
-- url     : https://prove2.me/submissions/2a280fbf-4114-4578-b33f-80496983afb7

import Mathlib
import Definitions.hex_61.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieEta
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Definitions.hex_95.hex_9b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AlTieLG
import Theorems.hex_16.hex_74.Thm_Formalism_FourierDecayAlt_P_S6x3_exists_theta
import Theorems.hex_1a.hex_bd.Thm_Formalism_FourierDecayAlt_P_S6x4_exists_theta
import Theorems.hex_d5.hex_71.Thm_Formalism_HermitianLattices_Ext_L3_D2_exists_theta
import Theorems.hex_13.hex_74.Thm_Formalism_HermitianLattices_Ext_L3_idealPowerSpanBounds_exists_theta
import Theorems.hex_84.hex_5d.Thm_Formalism_L2_SG_Pf_LocModel_LM_exists_theta
import Theorems.hex_4b.hex_af.Thm_Formalism_L2_SG_Pf_LocUnramP_exists_theta
import Theorems.hex_7c.hex_c5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_exists_theta
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AlTieLG
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.AlTie
  Formalism.L2.SG.Pf.AlTieEta Filter Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (p : PlF D) {θ : D.host.E} {c tr nm : 𝓞 D.host.F}
namespace Formalism.L2.SG.Pf.AlTieLG
theorem _root_.solution : ∃ θ c tr nm, ThetaAt p θ c tr nm := by
  obtain ⟨θ, c, tr, nm, h1, h2, h3, h4, h5⟩ := Formalism.L2.SG.Pf.LocUnramP.exists_theta (p := p)
  exact ⟨θ, c, tr, nm, ⟨h1, h2, h3, h4, h5⟩⟩
end Formalism.L2.SG.Pf.AlTieLG
