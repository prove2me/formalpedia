-- Prove2me | solution 1 for GlobalTheory.DedekindCodimG.eq_of_le_of_finrank_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:03:03.462075+00:00
-- url     : https://prove2.me/submissions/37549026-c6fc-4121-bdb7-14672bd3d6c8

import Mathlib
import Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
import Theorems.hex_b2.hex_4f.Thm_GlobalTheory_DedekindCodimG_finite_quot
import Theorems.hex_06.hex_06.Thm_GlobalTheory_DedekindCodimG_finrank_quot_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodimG
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
namespace GlobalTheory.DedekindCodimG
theorem _root_.solution (I J : Ideal A) (hI : I ≠ ⊥) (hIJ : I ≤ J)
    (hr : Module.finrank k (A ⧸ I) ≤ Module.finrank k (A ⧸ J)) : I = J := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.2 hIJ
  have hJ : J ≠ ⊥ := fun h => hI (by rw [h]; exact (zero_mul L : (0 : Ideal A) * L = 0))
  have hL : L ≠ ⊥ := fun h => hI (by rw [h]; exact (mul_zero J : J * (0 : Ideal A) = 0))
  rw [finrank_quot_mul J L hJ hL] at hr
  have h0 : Module.finrank k (A ⧸ L) = 0 := by omega
  haveI := finite_quot (k := k) L hL
  have hs : Subsingleton (A ⧸ L) := Module.finrank_zero_iff.1 h0
  rw [Ideal.Quotient.subsingleton_iff.1 hs, Ideal.mul_top]
end GlobalTheory.DedekindCodimG
