-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FibQ.gS_mem_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:12:45.009683+00:00
-- url     : https://prove2.me/submissions/300d96aa-f1ce-4034-ba0f-9b7600ccbffb

import Mathlib
import Definitions.hex_ff.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocUSubOne
import Definitions.hex_71.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RepAtTup
import Definitions.hex_1c.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TypedSplit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_09.hex_d8.Thm_Formalism_L2_SG_Pf_BBTie_bt_g_mem_iff
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FibQ
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups PI.PairValDefs PI.NRCW IsDedekindDomain
  Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Zd : LocDat D)
namespace Formalism.L2.SG.Pf.FibQ
theorem _root_.solution (p : PlF D) {sg} (hsg : (D.s.atP p).split = some sg) :
    ∀ P : HeightOneSpectrum (𝓞 D.host.E), P.asIdeal.comap (algebraMap (𝓞 D.host.F) (𝓞 D.host.E)) = p.asIdeal →
      ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal := fun P hP =>
  (Formalism.L2.SG.Pf.BBTie.bt_g_mem_iff p P hP).2 (by rw [← D.s_split p, hsg]; rfl)
end Formalism.L2.SG.Pf.FibQ
