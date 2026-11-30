-- Prove2me | solution 1 for GlobalTheory.PlaceExt.mem_integralClosure_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:08:37.382433+00:00
-- url     : https://prove2.me/submissions/492522cf-ecb3-48e3-b289-0fe57488bfc1

import Mathlib
import Definitions.hex_9e.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_ValuationResidueLemmas
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_HDiscAC
import Definitions.hex_0c.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderStatement
import Definitions.hex_55.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemIntegralClosureOfMemSpan
import Theorems.hex_c9.hex_b7.Thm_GlobalTheory_PlaceExt_isInteger_of_map
import Theorems.hex_04.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_T0_ValPl_algebraMap_OL_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.T0
open scoped TensorProduct
open GlobalTheory
open GlobalTheory.PlaceExt
variable {R R' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [CommRing R']
  [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')]
variable {F F' : Type} [Field F] [Algebra R F] [IsFractionRing R F] [Field F'] [Algebra R' F']
  [IsFractionRing R' F'] [Algebra F F'] [Algebra R F'] [IsScalarTower R F F']
  [IsScalarTower R R' F']
variable {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L]
  [Algebra R L] [IsScalarTower R F L]
namespace GlobalTheory.PlaceExt
theorem _root_.solution (l : L)
    (hl : (1 : F') ⊗ₜ[F] l ∈ Submodule.span R'
      ((fun b : L => (1 : F') ⊗ₜ[F] b) '' (integralClosure R L : Set L))) :
    l ∈ integralClosure R L := by
  classical
  haveI := integralClosure.isDedekindDomain R F L
  haveI := integralClosure.isFractionRing_of_finite_extension (A := R) F L
  haveI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective R L).2 (ValPl.algebraMap_OL_injective (F := F))
  haveI := IsIntegralClosure.module_free R F L (integralClosure R L)
  haveI := IsIntegralClosure.isLocalization R F L (integralClosure R L)
  let b := Module.Free.chooseBasis R (integralClosure R L)
  let bL := b.localizationLocalization F (nonZeroDivisors R) L
  let bA := Algebra.TensorProduct.basis F' bL
  have key : ∀ x ∈ Submodule.span R'
      ((fun b : L => (1 : F') ⊗ₜ[F] b) '' (integralClosure R L : Set L)),
      ∀ i, ∃ r' : R', algebraMap R' F' r' = bA.repr x i := by
    intro x hx i
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      refine ⟨algebraMap R R' (b.repr ⟨y, hy⟩ i), ?_⟩
      have := b.localizationLocalization_repr_algebraMap F (nonZeroDivisors R) L ⟨y, hy⟩ i
      simp only [bA, Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply]
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R F F', ← this]
      rfl
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨s, hs⟩ := hy
      exact ⟨r + s, by simp [hr, hs]⟩
    | smul a x _ hx =>
      obtain ⟨r, hr⟩ := hx
      refine ⟨a * r, ?_⟩
      rw [← IsScalarTower.algebraMap_smul F' a x, map_smul, Finsupp.smul_apply, map_mul, hr,
        smul_eq_mul]
  have hc : ∀ i, ∃ r : R, algebraMap R F r = bL.repr l i := by
    intro i
    obtain ⟨r', hr'⟩ := key _ hl i
    apply isInteger_of_map (F' := F') r'
    simpa only [bA, Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply]
      using hr'
  rw [← bL.linearCombination_repr l, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  obtain ⟨r, hr⟩ := hc i
  rw [← hr, IsScalarTower.algebraMap_smul]
  refine Subalgebra.smul_mem _ ?_ _
  simp only [bL, Module.Basis.localizationLocalization_apply]
  exact (b i).2
end GlobalTheory.PlaceExt
