-- Prove2me | solution 1 for GlobalTheory.NoPr.Model.not_gp_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:20:52.878355+00:00
-- url     : https://prove2.me/submissions/4968f5e2-9808-4683-a63b-e19d946fa402

import Mathlib
import Definitions.hex_a8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKFIff
import Definitions.hex_84.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UniqGapOfUniq
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DecLowAndDecInfAndKFinSmooth
import Definitions.hex_a1.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AmpOrbClosed
import Definitions.hex_c8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AmpKF0IffGapIn
import Theorems.hex_d8.hex_ca.Thm_GlobalTheory_NoPr_Model_gp_gap
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.NoPr GlobalTheory.NoPr.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.FourierDecayAlt.ThreeDimData
namespace GlobalTheory.NoPr.Model
theorem _root_.solution (r : ℕ) (ε : Fin (2 * r + 0 + 1) → Bool) (mu : Fin (2 * r + 0 + 1) → ℝ) : ¬ Gp 0 r ε mu :=
  fun H => absurd (gp_gap H).1 (by decide)
end GlobalTheory.NoPr.Model
