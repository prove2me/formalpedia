-- Prove2me | solution 1 for GlobalTheory.CapFrame.mul_inv_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:05.095729+00:00
-- url     : https://prove2.me/submissions/b4037b13-5b04-475a-8c30-e4edaebfe04d

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrameWConjMatrixUnits
import Theorems.hex_32.hex_b1.Thm_GlobalTheory_CapFrame_inv_mul_U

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
variable {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
namespace GlobalTheory.CapFrame
theorem _root_.solution (hU : gᴴ * Hpk k r * g = Hpk k r) : g * g⁻¹ = 1 :=
  mul_eq_one_comm.mp (inv_mul_U hU)
end GlobalTheory.CapFrame
