-- Prove2me | solution 1 for GlobalTheory.KeyOriginRetract.map_mem_max_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T01:13:38.389098+00:00
-- url     : https://prove2.me/submissions/1a70541b-94b3-427b-8ae8-b20e7f9f040a

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_24.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittingDatumBaseChangeLocalEnlargementStatement
import Definitions.hex_44.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalRingModTEmbedsStrictHenselianStatement
import Definitions.hex_9d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnlargeStrictHenselisationRetractMod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.KeyOriginRetract
namespace GlobalTheory.KeyOriginRetract
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] (a : R) : f a ∈ maximalIdeal S ↔ a ∈ maximalIdeal R :=
  ⟨fun h => (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (hu.map f), fun h => map_nonunit f a h⟩
end GlobalTheory.KeyOriginRetract
