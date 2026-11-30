-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.sset_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:24:47.16513+00:00
-- url     : https://prove2.me/submissions/75d6ed63-253f-4adb-9833-73c5873a5d31

import Definitions.hex_72.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_OrbitIdentity
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_1d.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagSpanVanishing
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ca.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_FlagStabClosed
import Theorems.hex_04.hex_67.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_flagStab_closed
import Theorems.hex_9e.hex_4b.Thm_Formalism_FourierDecayAlt_P_standard_flag_property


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
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.C2
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : StdZ k r z) : IsClosed (Sset k r z) := by
  rw [← Formalism.FourierDecayAlt.P.standard_flag_property k r z hz]
  exact flagStab_closed z
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
