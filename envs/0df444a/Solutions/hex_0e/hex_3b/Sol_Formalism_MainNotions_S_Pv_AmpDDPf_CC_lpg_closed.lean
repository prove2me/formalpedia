-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.lpg_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:22:26.821662+00:00
-- url     : https://prove2.me/submissions/d87e2510-a444-4d45-ac94-7d9774f48de5

import Definitions.hex_72.hex_3d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_OrbitIdentity
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_1d.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagSpanVanishing
import Definitions.hex_9b.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZhatSectionExists
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ca.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_FlagStabClosed
import Theorems.hex_b8.hex_50.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_ltset_closed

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
theorem _root_.solution {m : ℕ} (P : Matrix (Fin m) (Fin m) ℂ) : IsClosed (LPg P) := by
  have hc : Continuous (fun l : Matrix (Fin m) (Fin m) ℂ => P⁻¹ * l * P) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact (ltset_closed m).inter ((ltset_closed m).preimage hc)
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
