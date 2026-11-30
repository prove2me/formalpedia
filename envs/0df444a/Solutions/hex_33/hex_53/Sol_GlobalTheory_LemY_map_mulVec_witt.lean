-- Prove2me | solution 1 for GlobalTheory.LemY.map_mulVec_witt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:32:19.978837+00:00
-- url     : https://prove2.me/submissions/34e68e87-76f9-4c34-a7a0-ae49290e67b7

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegralStatement
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY
namespace GlobalTheory.LemY
theorem _root_.solution (p : ℕ) [Fact p.Prime] {S K : Type} [CommRing S] [CommRing K] (f : S →+* K) (d : ℕ)
    (U : Matrix (Fin d) (Fin d) (WittVector p S)) (B : Fin d → WittVector p S) (i : Fin d) :
    WittVector.map f ((U *ᵥ B) i) = (U.map (WittVector.map f) *ᵥ (fun j => WittVector.map f (B j))) i := by
  rw [RingHom.map_mulVec]; rfl
end GlobalTheory.LemY
