-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_quotient_add_one_of_mem_minimalPrimes_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:51:25.452157+00:00
-- url     : https://prove2.me/submissions/abb6808d-3abc-4f07-9f78-33e5e974148a

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Theorems.hex_84.hex_48.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_of_mem_minimalPrimes

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution {g : MvPolynomial (Fin d) K}
    (hg : g ∉ I) {J : Ideal (MvPolynomial (Fin d) K)}
    (hJ : J ∈ (I ⊔ Ideal.span {g}).minimalPrimes) :
    ringKrullDim (MvPolynomial (Fin d) K ⧸ J) + 1 = ringKrullDim (MvPolynomial (Fin d) K ⧸ I) := by
  have hIJ : I ≤ J := le_sup_left.trans hJ.1.2
  have hf : Ideal.Quotient.mk I g ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hJ' : J.map (Ideal.Quotient.mk I) ∈ (Ideal.span {Ideal.Quotient.mk I g}).minimalPrimes := by
    have h := Ideal.minimalPrimes_map_of_surjective (Ideal.Quotient.mk_surjective (I := I))
      (Ideal.span {g})
    rw [Ideal.map_span, Set.image_singleton, Ideal.mk_ker, sup_comm] at h
    rw [h]
    exact ⟨J, hJ, rfl⟩
  have h := ringKrullDim_quotient_add_one_of_mem_minimalPrimes K hf hJ'
  rwa [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hIJ)] at h
end Nikodym.LowerBound
