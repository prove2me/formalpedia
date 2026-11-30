-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.localLength_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:13:43.626871+00:00
-- url     : https://prove2.me/submissions/1e0a0b99-40ae-4304-a65e-8cd340f9f047

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {R : Type} [CommRing R]
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution {I Q : Ideal R} [Q.IsPrime] (h : ¬ I ≤ Q) : localLength I Q = 0 := by
  obtain ⟨a, ha, haQ⟩ := SetLike.not_le_iff_exists.1 h
  rw [localLength, Module.length_eq_zero_iff, Ideal.Quotient.subsingleton_iff]
  have hu : IsUnit (algebraMap R (Localization.AtPrime Q) a) :=
    IsLocalization.map_units _ (⟨a, haQ⟩ : Q.primeCompl)
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ ha) hu
end GlobalTheory.ChowHt.Associativity
