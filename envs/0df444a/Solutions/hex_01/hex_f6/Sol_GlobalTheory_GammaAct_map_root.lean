-- Prove2me | solution 1 for GlobalTheory.GammaAct.map_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:06:56.168249+00:00
-- url     : https://prove2.me/submissions/f43578c2-14f5-4bd6-8b72-033ceed9369d

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphismStatement
import Definitions.hex_a4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransport
import Theorems.hex_d6.hex_82.Thm_GlobalTheory_GammaAct_frob_symm_comm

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
theorem _root_.solution (G : PreTilt O p ≃+* PreTilt O p) (ε : PreTilt O p) :
    G (root ε) = root (G ε) := frob_symm_comm G ε
end GlobalTheory.GammaAct
