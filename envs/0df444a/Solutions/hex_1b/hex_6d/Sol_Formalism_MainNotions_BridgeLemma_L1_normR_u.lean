-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.L1.normR_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:35.241069+00:00
-- url     : https://prove2.me/submissions/ea9d55bc-9d6f-44ea-80d4-075bebbc0225

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_42.hex_aa.Def_Formalism_FlagUnipotentLattices_HalfDifferenceL1Bound
import Definitions.hex_50.hex_6f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LeadingMinorEqDetSubmatrix
import Definitions.hex_3f.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalL1StatementOfProjectors
import Theorems.hex_54.hex_c5.Thm_Formalism_MainNotions_BridgeLemma_L1_norm_poincareLift_sq_le
import Theorems.hex_6f.hex_15.Thm_Formalism_MainNotions_BridgeLemma_L1_normR_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Kronecker
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.REAL
open Formalism.MainNotions.BridgeLemma.L1
variable {n : ℕ}
attribute [local instance] Matrix.frobeniusNormedAddCommGroup
namespace Formalism.MainNotions.BridgeLemma.L1
theorem _root_.solution {ε : Fin n → Bool} {s : Bool} {u : Matrix (Fin n) (SgIx ε s) ℂ} (hu : hsR (u - P0 ε s) < 1 / 16) :
    ‖u‖ ≤ Real.sqrt n + 1 / 4 := by
  have h1 := normR_lt hu
  have h2 : ‖u‖ ≤ ‖P0 ε s‖ + ‖u - P0 ε s‖ := by
    calc ‖u‖ = ‖P0 ε s + (u - P0 ε s)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have := norm_poincareLift_sq_le ε s
  linarith
end Formalism.MainNotions.BridgeLemma.L1
