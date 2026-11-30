-- Prove2me | solution 1 for GlobalTheory.Henselisation.EtNbhd.flat_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:46:06.753199+00:00
-- url     : https://prove2.me/submissions/a83baa9d-e9e1-48ca-9578-6e8ebc195725

import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_9c.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatLocalRingPointedEtaleNeighbourhood

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
open GlobalTheory GlobalTheory.Henselisation
namespace GlobalTheory.Henselisation
namespace EtNbhd
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), Module.Flat R i.B := by
  intro R _ _ i
  haveI : Module.Flat i.A i.B := IsLocalization.flat i.B i.q.primeCompl
  exact Module.Flat.trans R i.A i.B
end EtNbhd
end GlobalTheory.Henselisation
