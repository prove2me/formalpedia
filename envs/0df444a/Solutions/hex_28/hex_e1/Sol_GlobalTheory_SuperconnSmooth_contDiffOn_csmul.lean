-- Prove2me | solution 1 for GlobalTheory.SuperconnSmooth.contDiffOn_csmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:00:45.819094+00:00
-- url     : https://prove2.me/submissions/a707ae1a-1049-46c0-b02a-bf9b6757fcc5

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnSuperconn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SuperconnSmooth
variable {X V W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W] [SMulCommClass ℝ ℂ W]
  {f : V → W} {U : Set V} {p v : X → V} {s : Set X}
namespace GlobalTheory.SuperconnSmooth
theorem _root_.solution {m : ℕ} {c : X → ℂ} {w : X → Ext m} (hc : ContDiffOn ℝ ∞ c s)
    (hw : ContDiffOn ℝ ∞ w s) : ContDiffOn ℝ ∞ (fun x => c x • w x) s :=
  contDiffOn_pi.2 fun S => hc.mul (contDiffOn_pi.1 hw S)
end GlobalTheory.SuperconnSmooth
