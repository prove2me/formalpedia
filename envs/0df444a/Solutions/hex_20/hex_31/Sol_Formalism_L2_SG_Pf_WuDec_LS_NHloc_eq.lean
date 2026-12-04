-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WuDec.LS.NHloc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T14:40:24.937876+00:00
-- url     : https://prove2.me/submissions/41a2967e-1663-41fd-9079-8684761b94bf

import Definitions.hex_19.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_WeightedGaugeFactors_FactsDS
import Mathlib
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
import Definitions.hex_dc.hex_7d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_CoefWeightedLocHolds
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_82.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FormalDegreeSquareIntegrable_Closed
import Definitions.hex_85.hex_37.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ExpansionFromLemmaB
import Definitions.hex_ce.hex_0e.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_LocScalar
import Theorems.hex_b0.hex_fd.Thm_Formalism_L2_SG_Pf_WuDec_Hloc_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec Formalism.L2.SG.Pf.WuDec.LS
open Formalism.L2.SG.Pf.WuDec
open Classical Formalism.L2.SG.Pf.WFL
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.WuDec.LS
theorem _root_.solution (v : InfinitePlace X.B.I.F) : NHloc X u v = QPK.prodSet (Nloc X u v) (Hfix X u v) := by
  unfold NHloc QPK.prodSet Hfix; rw [Hloc_eq]
end Formalism.L2.SG.Pf.WuDec.LS
