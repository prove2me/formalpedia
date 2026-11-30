-- Prove2me | solution 1 for GlobalTheory.T.exists_specialisation_to_strictlyHenselian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:50:58.865609+00:00
-- url     : https://prove2.me/submissions/ea380c39-fb61-464c-8207-cf5eb80dd0fb

import Mathlib
import Definitions.hex_04.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecialisationToStrictlyHenselian
import Mathlib
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff
import Definitions.hex_ab.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpecialisationToStrictlyHenselianStatement
import Theorems.hex_bd.hex_b3.Thm_GlobalTheory_Specialise_specialisation_exists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R S O : Type) [CommRing R] [CommRing S] [IsLocalRing S] [CommRing O]
    [HenselianLocalRing O] [IsSepClosed (IsLocalRing.ResidueField O)] [Algebra R S] [Algebra R O]
    (Q y : Ideal R) [Q.IsPrime] [y.IsPrime], Q ≤ y →
    (IsLocalRing.maximalIdeal S).comap (algebraMap R S) = y →
    (IsLocalRing.maximalIdeal O).comap (algebraMap R O) = Q →
    Module.Flat R S → GlobalTheory.LocAcyc.LocPiecesEtale R S → Nonempty (S →ₐ[R] O) := by
  first | exact @GlobalTheory.Specialise.specialisation_exists | exact GlobalTheory.Specialise.specialisation_exists | (intros; apply GlobalTheory.Specialise.specialisation_exists <;> assumption)
end _root_.GlobalTheory.T
