-- Prove2me | solution 1 for P2M_GlobalTheory_PtFib_mk_smul__ebe93c634927
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:41:12.50605+00:00
-- url     : https://prove2.me/submissions/99fc53d4-e93f-4db7-b460-b2a882675bc1

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMass
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieBundleIntersection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.PtFib
open MulAction GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]
namespace GlobalTheory.PtFib
theorem _root_.solution {T α : Type} [Group T] [MulAction T α] (t : T) (x : α) :
    (Quotient.mk'' (t • x) : orbitRel.Quotient T α) = Quotient.mk'' x :=
  Quotient.sound' (mem_orbit x t)
end GlobalTheory.PtFib
