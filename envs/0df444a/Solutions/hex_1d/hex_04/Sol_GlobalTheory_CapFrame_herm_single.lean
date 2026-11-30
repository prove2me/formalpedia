-- Prove2me | solution 1 for GlobalTheory.CapFrame.herm_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:15:24.808206+00:00
-- url     : https://prove2.me/submissions/af8caf68-b2fa-44ac-a8b3-c06843039188

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_b7.hex_78.Thm_GlobalTheory_CapFrame_Hpk_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CapFrame
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (v : Fin (2 * r + k + 1) → ℂ) (j) :
    herm (Hpk k r) v (Pi.single j 1) = sgnIx k r j * v (dualIx k r j) := by
  unfold herm
  rw [← Pi.single_star, star_one, single_one_dotProduct, Hpk_mulVec]
end GlobalTheory.CapFrame
