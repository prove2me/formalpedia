-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.sfin_muN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:53:44.739305+00:00
-- url     : https://prove2.me/submissions/6d032f1e-38bf-48d5-8668-e3caf96f342d

import Definitions.hex_ac.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_MsetOfClosed
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_18.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_PairMeasBad
import Theorems.hex_24.hex_c9.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_sFinite_haarLie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution (L : LocBessel k r) : SFinite L.μN := by
  exact Formalism.MainNotions.FrameBoundFromBesselTorus.sFinite_haarLie _ _
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
