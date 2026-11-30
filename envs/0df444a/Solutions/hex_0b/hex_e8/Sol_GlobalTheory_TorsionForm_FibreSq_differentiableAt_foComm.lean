-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FibreSq.differentiableAt_foComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:16.907082+00:00
-- url     : https://prove2.me/submissions/e3a2dc98-45df-4080-969e-fbcc9c72efcf

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Theorems.hex_65.hex_9e.Thm_GlobalTheory_TorsionForm_FibreSq_hasFDerivAt_foComm_term

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FibreSq
open GlobalTheory.TorsionForm
variable {V K : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype K] {m : ℕ}
namespace GlobalTheory.TorsionForm.FibreSq
theorem _root_.solution (c : K → V → ℂ) (ε : K → Ext m →L[ℂ] Ext m) (v : K → V → V)
    (ρ : V → ℂ) (s : V → Ext m) (P : V) (hρ : DifferentiableAt ℝ (fderiv ℝ ρ) P)
    (hs : DifferentiableAt ℝ s P) (hc : ∀ k, DifferentiableAt ℝ (c k) P)
    (hv : ∀ k, DifferentiableAt ℝ (v k) P) :
    DifferentiableAt ℝ (fun Q => foComm c ε v ρ Q (s Q)) P :=
  DifferentiableAt.fun_sum fun k _ =>
    (hasFDerivAt_foComm_term (c k) (ε k) (v k) ρ s P hρ hs (hc k) (hv k)).1
end GlobalTheory.TorsionForm.FibreSq
