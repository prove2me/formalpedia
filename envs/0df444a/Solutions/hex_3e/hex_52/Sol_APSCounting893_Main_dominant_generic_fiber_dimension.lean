-- Prove2me | solution 1 for APSCounting893.Main.dominant_generic_fiber_dimension
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T19:04:28.009838+00:00
-- url     : https://prove2.me/submissions/9fcfae26-c1fc-45d3-8bec-baa9167e8bbf

import Mathlib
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

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma algebraic_dimension_tower (k B A L T E : Type)
    [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Field L] [Algebra k L] [Algebra B L] [IsScalarTower k B L] [FaithfulSMul B L]
    [Algebra.IsAlgebraic B L]
    [CommRing T] [IsDomain T] [Algebra L T] [Algebra.FiniteType L T]
    [Field E] [Algebra k E] [Algebra L E] [IsScalarTower k L E]
    [Algebra A E] [IsScalarTower k A E] [FaithfulSMul A E] [Algebra.IsAlgebraic A E]
    [Algebra T E] [IsScalarTower L T E] [FaithfulSMul T E] [Algebra.IsAlgebraic T E] :
    ringKrullDim T+ringKrullDim B=ringKrullDim A := by
  have hAT : Algebra.trdeg k A=Algebra.trdeg k E := by
    have h := trdeg_add_eq k A (A:=E)
    have hz : Algebra.trdeg A E=0 := trdeg_eq_zero
    rwa [hz,add_zero] at h
  have hLT : Algebra.trdeg L T=Algebra.trdeg L E := by
    have h := trdeg_add_eq L T (A:=E)
    have hz : Algebra.trdeg T E=0 := trdeg_eq_zero
    rwa [hz,add_zero] at h
  have hBL : Algebra.trdeg k B=Algebra.trdeg k L := by
    have h := trdeg_add_eq k B (A:=L)
    have hz : Algebra.trdeg B L=0 := trdeg_eq_zero
    rwa [hz,add_zero] at h
  have hSum : Algebra.trdeg L T+Algebra.trdeg k B=Algebra.trdeg k A := by
    rw [hLT,hBL,hAT,add_comm,trdeg_add_eq k L]
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType L T,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k B,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k A]
  have h := congrArg Cardinal.toENat hSum
  simp only [map_add] at h
  exact_mod_cast h
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma generic_tensor_scalar_tower (k B A L : Type) [CommRing k] [CommRing B] [CommRing A]
    [CommRing L] [Algebra k B] [Algebra k A] [Algebra B A] [IsScalarTower k B A]
    [Algebra k L] [Algebra B L] [IsScalarTower k B L] :
    letI : Algebra A (L ⊗[B] A) := Algebra.TensorProduct.rightAlgebra
    IsScalarTower k A (L ⊗[B] A) := by
  letI : Algebra A (L ⊗[B] A) := Algebra.TensorProduct.rightAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro c
  rw [IsScalarTower.algebraMap_apply k B A]
  change algebraMap k (L ⊗[B] A) c=algebraMap A (L ⊗[B] A) (algebraMap B A (algebraMap k B c))
  rw [←IsScalarTower.algebraMap_apply B A (L ⊗[B] A)]
  exact IsScalarTower.algebraMap_apply k B (L ⊗[B] A) c
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped TensorProduct
namespace APSCounting893.Main
lemma dominant_generic_fiber_dimension_proof (k B A : Type)
    [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra B A] [IsScalarTower k B A] (hBA : Function.Injective (algebraMap B A)) :
    ringKrullDim (FractionRing B ⊗[B] A)+ringKrullDim B=ringKrullDim A := by
  classical
  letI : Algebra.FiniteType B A := Algebra.FiniteType.of_restrictScalars_finiteType k B A
  let L := FractionRing B
  let T := L ⊗[B] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  letI : IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors B)) T :=
    IsLocalization.tensorRight L (nonZeroDivisors B)
  have hNZ : Algebra.algebraMapSubmonoid A (nonZeroDivisors B)≤nonZeroDivisors A :=
    map_le_nonZeroDivisors_of_injective _ hBA le_rfl
  letI : IsDomain T := IsLocalization.isDomain_of_le_nonZeroDivisors T hNZ
  letI : IsScalarTower k A T := generic_tensor_scalar_tower k B A L
  let E := FractionRing T
  letI : Algebra.IsAlgebraic A T := IsLocalization.isAlgebraic T
    (Algebra.algebraMapSubmonoid A (nonZeroDivisors B))
  letI : Algebra.IsAlgebraic T E := IsLocalization.isAlgebraic E (nonZeroDivisors T)
  letI : Algebra.IsAlgebraic A E := Algebra.IsAlgebraic.trans A T E
  letI : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr
    (IsLocalization.injective T hNZ)
  letI : FaithfulSMul A E := (faithfulSMul_iff_algebraMap_injective A E).mpr (by
    rw [IsScalarTower.algebraMap_eq A T E]
    exact (IsFractionRing.injective T E).comp (FaithfulSMul.algebraMap_injective A T))
  letI : Algebra.IsAlgebraic B L := IsLocalization.isAlgebraic L (nonZeroDivisors B)
  exact algebraic_dimension_tower k B A L T E
end APSCounting893.Main
end Component_3

open APSCounting893.Main
open scoped TensorProduct
theorem solution (k B A : Type)
    [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    [Algebra B A] [IsScalarTower k B A] (hBA : Function.Injective (algebraMap B A)) :
    ringKrullDim (FractionRing B ⊗[B] A)+ringKrullDim B=ringKrullDim A := by
  exact dominant_generic_fiber_dimension_proof k B A hBA
