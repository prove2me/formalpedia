-- Prove2me | solution 1 for P2M_GlobalTheory_OffDiagK_mul_star_self__b749651f0c78
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:42:44.761393+00:00
-- url     : https://prove2.me/submissions/feef2887-ca89-44bc-a96d-cc344fab7c53

import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_74.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PseudoUnitaryOffDiagNormSqZeroIffMemMaxCompact
import Theorems.hex_bb.hex_c1.Thm_P2M_GlobalTheory_OffDiagK_star_mul_self__8cd6e27a1e29

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open Formalism.REAL (UJ KG toM toMK muK expG inG Jm Kset)
open GlobalTheory GlobalTheory.OffDiagK
namespace GlobalTheory.OffDiagK
theorem _root_.solution (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self']
end GlobalTheory.OffDiagK
