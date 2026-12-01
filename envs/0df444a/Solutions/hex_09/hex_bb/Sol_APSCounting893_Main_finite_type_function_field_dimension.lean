-- Prove2me | solution 1 for APSCounting893.Main.finite_type_function_field_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T18:56:16.839952+00:00
-- url     : https://prove2.me/submissions/4d4973d4-a41f-48f4-972c-6d74861e903b

import Theorems.hex_7c.hex_95.Thm_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_type_function_field_dimension_proof
    (k B L E : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra k L] [IsScalarTower k B L] [Field E] [Algebra k E] [Algebra L E]
    [IsScalarTower k L E] (n : ℕ) (hE : Algebra.trdeg k E=(n : Cardinal)) :
    ringKrullDim B+(Cardinal.toENat (Algebra.trdeg L E) : WithBot ℕ∞)=n := by
  have hFrac : Algebra.trdeg k B=Algebra.trdeg k L := by
    letI : Algebra.IsAlgebraic B L := IsLocalization.isAlgebraic L (nonZeroDivisors B)
    have h := trdeg_add_eq k B (A:=L)
    have hZero : Algebra.trdeg B L=0 := trdeg_eq_zero
    rw [hZero,add_zero] at h
    exact h
  have hTotal : Algebra.trdeg k B+Algebra.trdeg L E=(n : Cardinal) := by
    rw [hFrac,trdeg_add_eq k L,hE]
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B]
  have h := congrArg Cardinal.toENat hTotal
  simp only [map_add,Cardinal.toENat_nat] at h
  exact_mod_cast h
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (k B L E : Type) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra k L] [IsScalarTower k B L] [Field E] [Algebra k E] [Algebra L E]
    [IsScalarTower k L E] (n : ℕ) (hE : Algebra.trdeg k E=(n : Cardinal)) :
    ringKrullDim B+(Cardinal.toENat (Algebra.trdeg L E) : WithBot ℕ∞)=n := by
  exact finite_type_function_field_dimension_proof k B L E n hE
