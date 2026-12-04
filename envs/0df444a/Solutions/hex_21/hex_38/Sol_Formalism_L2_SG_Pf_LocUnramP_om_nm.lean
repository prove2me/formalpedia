-- Prove2me | solution 1 for Formalism.L2.SG.Pf.LocUnramP.om_nm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:00:28.680457+00:00
-- url     : https://prove2.me/submissions/042715c1-46d8-4ce5-b06c-6ef064baad8b

import Mathlib
import Definitions.hex_ae.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocalAdditiveCharContinuous
import Definitions.hex_7b.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUnram
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocUnramP
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel Formalism.L2.SG.Pf.LocCP
attribute [local instance] Formalism.BasicNotions.Host.cmStar factRes
variable {D : D7} (p : PlF D)
variable (θ : D.host.E) (c tr nm : 𝓞 D.host.F)
namespace Formalism.L2.SG.Pf.LocUnramP
theorem _root_.solution (hnm : ((nm : D.host.F) : D.host.E) = θ * D.conjF θ) :
    (D.s.atP p).ιE θ * (D.s.atP p).cj ((D.s.atP p).ιE θ) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((D.s.atP p).ιF (nm : D.host.F)) := by
  rw [(D.s.atP p).cj_ιE, ← map_mul, ← hnm]
  exact (D.s.atP p).compat _
end Formalism.L2.SG.Pf.LocUnramP
