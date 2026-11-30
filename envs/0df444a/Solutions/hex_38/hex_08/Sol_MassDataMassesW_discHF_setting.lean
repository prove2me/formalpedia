-- Prove2me | solution 1 for MassDataMassesW.discHF_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:09:29.008079+00:00
-- url     : https://prove2.me/submissions/1c7e1e66-6ab3-47c3-9f6f-5d886cdd58f2

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_91.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_ExFDStabFin
import Definitions.hex_68.hex_c3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_IsHermNDOfSetting
import Theorems.hex_c6.hex_7b.Thm_MassDataMassesW_isCMExt_of_cmData
import Theorems.hex_a0.hex_ef.Thm_MassDataMassesW_isHermND_of_setting
import Theorems.hex_c3.hex_53.Thm_PI_VolSemiDirect_W_Lc_tensor_adele_topology_holds
import Theorems.hex_f3.hex_ef.Thm_PI_VolSemiDirect_W_discHA_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge
  Formalism.L2.SG.TypedSets
open scoped TensorProduct
open MassDataMassesW
namespace MassDataMassesW
theorem _root_.solution {D : D7} (X : HidaSetting D) : DiscreteTopology (HFinIn (AF X.B.I.F) X.B.I.cm.sig X.B.I.J) :=
  ((PI.VolSemiDirect.W.discHA_of PI.VolSemiDirect.W.Lc.tensor_adele_topology_holds) X.B.I.F X.B.I.E X.B.I.cm.sig
    (isCMExt_of_cmData X.B.I.cm) X.B.I.n X.B.I.J (isHermND_of_setting X)).2
end MassDataMassesW
