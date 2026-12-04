-- Prove2me | solution 1 for PI.AprimeInfW.hinfFin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:45:04.827866+00:00
-- url     : https://prove2.me/submissions/8dc75430-78b1-4a85-b47b-05edb8dfe527

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_8a.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_AinfValueOf
import Definitions.hex_68.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_ContinuousSplitA
import Definitions.hex_0b.hex_93.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_GinfTestHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub
  Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
namespace PI.AprimeInfW
theorem _root_.solution (hC : MassDataMassesW.HinfCompact) : HinfFin := by
  intro D X hb FdN FdN' u u' hX
  have hH : (X.measW u').μHinf.IsHaarMeasure := (X.measW_norm u').2.1
  have hc : CompactSpace (Hsub (Ainf X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u')) := hC X u'
  exact @IsCompact.measure_lt_top _ _ _ _ hH.toIsFiniteMeasureOnCompacts _ (@isCompact_univ _ _ hc)
end PI.AprimeInfW
