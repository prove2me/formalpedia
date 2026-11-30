-- Prove2me | solution 1 for PIW.MassDataColumns.idxProdH_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:18.460271+00:00
-- url     : https://prove2.me/submissions/22333d48-09f1-42b2-94b8-aae9580eadce

import Definitions.hex_ac.hex_03.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxCount
import Definitions.hex_de.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_IdxAbs
import Definitions.hex_01.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxProd
import Theorems.hex_59.hex_d5.Thm_PIW_MassDataColumns_piH_mem_KvH
import Theorems.hex_af.hex_16.Thm_PI_MassDataKppVolLemmas_IdxAbs_relIndex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (hS : SurjH) (hL : LocH) : IdxProdH := by
  intro D X hb hK u hT hLv
  exact PI.MassDataKppVolLemmas.IdxAbs_relIndex (KHg X u) (unitaryLevelClosureSubgroup X hb u) (fun p : TypX X => piH X u p.1)
    (fun p : TypX X => KvH X u p.1) (fun p z hz => piH_mem_KvH X u p.1 z hz)
    (hS X hb hK u hT hLv) (hL X hb hK u hT hLv)
end PIW.MassDataColumns
