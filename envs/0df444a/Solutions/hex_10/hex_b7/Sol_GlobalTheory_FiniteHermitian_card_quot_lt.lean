-- Prove2me | solution 1 for GlobalTheory.FiniteHermitian.card_quot_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:35.793173+00:00
-- url     : https://prove2.me/submissions/a385ca49-e0dd-4cfe-9f18-c7aae2b0b3e7

import Mathlib
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.FiniteHermitian
namespace GlobalTheory.FiniteHermitian
theorem _root_.solution {R : Type} [CommRing R] [Finite R] (e : R) (he : e ≠ 0) :
    Nat.card (R ⧸ Ideal.span {e}) < Nat.card R := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk (Ideal.span {e})) :=
    Ideal.Quotient.mk_surjective
  refine lt_of_le_of_ne (Nat.card_le_card_of_surjective _ hsurj) fun h => he ?_
  have hb := (Nat.bijective_iff_surjective_and_card _).2 ⟨hsurj, h.symm⟩
  apply hb.1
  rw [map_zero]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self e)
end GlobalTheory.FiniteHermitian
