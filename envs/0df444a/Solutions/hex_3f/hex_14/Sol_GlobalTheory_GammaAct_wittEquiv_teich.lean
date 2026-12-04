-- Prove2me | solution 1 for GlobalTheory.GammaAct.wittEquiv_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:53:24.798239+00:00
-- url     : https://prove2.me/submissions/5485496c-f432-4868-8b7a-423f6867a5d9

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphismStatement
import Definitions.hex_a4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GammaAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
namespace GlobalTheory.GammaAct
theorem _root_.solution (G : PreTilt O p ≃+* PreTilt O p) (x : PreTilt O p) :
    wittEquiv G (WittVector.teichmuller p x) = WittVector.teichmuller p (G x) := by
  rw [wittEquiv_apply, WittVector.map_teichmuller]; rfl
end GlobalTheory.GammaAct
