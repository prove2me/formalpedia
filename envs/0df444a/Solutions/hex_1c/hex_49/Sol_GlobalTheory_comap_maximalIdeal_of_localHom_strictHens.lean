-- Prove2me | solution 1 for GlobalTheory.comap_maximalIdeal_of_localHom_strictHens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:10.238778+00:00
-- url     : https://prove2.me/submissions/02ac6481-d196-4cb6-8923-fe19eb1058ea

import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_1f.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselisation
import Definitions.hex_e7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleLocalizedPiecesTrans
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_11.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictHenselisationEtaleOverPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
open GlobalTheory
open IsLocalRing Polynomial
open scoped TensorProduct
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution {A B : Type} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (f : A →+* B) [IsLocalHom f] :
    (maximalIdeal B).comap f = maximalIdeal A := by
  ext x
  simp only [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
end _root_.GlobalTheory
end GlobalTheory
