-- Prove2me | solution 1 for LocMassOrdSC.measurable_conjugate_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:40:24.548526+00:00
-- url     : https://prove2.me/submissions/4919e34e-f1f4-4175-bb6c-bd75da520779

import Definitions.hex_3f.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_ContinuousHRRight
import Definitions.hex_f6.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassOrder_MeasurableConjugateCompact
import Theorems.hex_6a.hex_88.Thm_LocMassOrdSC_measConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LocMassOrdSC
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.LocVol MeasureTheory
  NumberField IsDedekindDomain LocMassOrdW
open scoped TensorProduct Classical
namespace LocMassOrdSC
theorem _root_.solution : MeasConjK := by
  intro F E _ _ _ _ _ σ n J ψ v r P Λ μG μS μS0 y h
  exact measConj σ J v Λ h.2.2.1 y
end LocMassOrdSC
