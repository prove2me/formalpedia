-- Prove2me | solution 1 for Nikodym.LowerBound.ringKrullDim_quotient_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:29:40.996367+00:00
-- url     : https://prove2.me/submissions/2f698757-0615-4c95-9b7a-8dcf25bd52c8

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_f2.hex_ce.Thm_Nikodym_LowerBound_homogenization_isHomogeneous
import Theorems.hex_21.hex_57.Thm_Nikodym_LowerBound_homogenization_le_comap
import Theorems.hex_f0.hex_79.Thm_Nikodym_LowerBound_homogenization_ne_top
import Theorems.hex_f5.hex_b0.Thm_Nikodym_LowerBound_comap_dehom_eq
import Theorems.hex_aa.hex_7d.Thm_Nikodym_LowerBound_one_mem_of_isHomogeneous_of_X_sub_one_mem
import Theorems.hex_84.hex_48.Thm_Nikodym_LowerBound_ringKrullDim_quotient_add_one_of_mem_minimalPrimes


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime] :
    ringKrullDim (MvPolynomial (Fin (d + 1)) K ⧸ homogenization I) =
      ringKrullDim (MvPolynomial (Fin d) K ⧸ I) + 1 := by
  have hI : I ≠ ⊤ := Ideal.IsPrime.ne_top'
  have hf : Ideal.Quotient.mk (homogenization I) (X 0 - 1) ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
    intro h
    exact homogenization_ne_top I hI ((Ideal.eq_top_iff_one _).mpr
      (one_mem_of_isHomogeneous_of_X_sub_one_mem (homogenization_isHomogeneous I) h))
  have hQ : (I.comap dehom).map (Ideal.Quotient.mk (homogenization I)) =
      Ideal.span {Ideal.Quotient.mk (homogenization I) (X 0 - 1)} := by
    rw [comap_dehom_eq, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
      Set.image_singleton]
  haveI : ((I.comap dehom).map (Ideal.Quotient.mk (homogenization I))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact homogenization_le_comap I)
  have hmin : (I.comap dehom).map (Ideal.Quotient.mk (homogenization I)) ∈
      (Ideal.span {Ideal.Quotient.mk (homogenization I) (X 0 - 1)}).minimalPrimes := by
    rw [← hQ, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have h := ringKrullDim_quotient_add_one_of_mem_minimalPrimes K hf hmin
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE (homogenization_le_comap I)),
    ringKrullDim_eq_of_ringEquiv (quotientComapDehomEquiv I).toRingEquiv] at h
  exact h.symm
end Nikodym.LowerBound
