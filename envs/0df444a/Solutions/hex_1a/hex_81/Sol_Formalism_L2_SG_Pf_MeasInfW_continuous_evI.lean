-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.continuous_evI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:47:03.359345+00:00
-- url     : https://prove2.me/submissions/bc837b79-11b5-47a4-9ed2-6b9dae7b7d2a

import Mathlib
import Definitions.hex_3a.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_MeasInfCut
import Definitions.hex_e3.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FundamentalEquivalence_FundamentalContinuity_AdelicIsomorphismStatement
import Definitions.hex_53.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ContinuousEvI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (v : InfinitePlace I.F) : Continuous (evI I v) :=
  (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous.comp (continuous_apply v)
end Formalism.L2.SG.Pf.MeasInfW
