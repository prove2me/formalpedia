-- Prove2me | solution 1 for GlobalTheory.BRing.a_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:31.087081+00:00
-- url     : https://prove2.me/submissions/f348806e-b8cd-42b9-a9bf-383c4f54ba45

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdOfDvdIterates
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfEqZero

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
open Polynomial WittVector GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory GlobalTheory.BRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
variable (ε : PreTilt O p)
namespace GlobalTheory.BRing
theorem _root_.solution (n : ℕ) : a ε n = n := map_natCast _ n
end GlobalTheory.BRing
