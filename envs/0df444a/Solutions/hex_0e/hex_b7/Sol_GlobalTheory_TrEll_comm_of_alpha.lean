-- Prove2me | solution 1 for GlobalTheory.TrEll.comm_of_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:05:55.107896+00:00
-- url     : https://prove2.me/submissions/68d59fde-8e7b-400f-828e-5003e67a4518

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_e9.hex_51.Thm_GlobalTheory_TrEll_algBase_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
theorem solution (f : (k ⊗[F] Fld P) →ₗ[k ⊗[F] E] (k ⊗[F] Fld P))
    (hf : ∀ y, f ((1 : k) ⊗ₜ[F] alpha P * y) = (1 : k) ⊗ₜ[F] alpha P * f y) (z y : k ⊗[F] Fld P) :
    f (z * y) = z * f y := by
  let S : Subalgebra (k ⊗[F] E) (k ⊗[F] Fld P) :=
    { carrier := {z | ∀ y, f (z * y) = z * f y}
      mul_mem' := fun {a b} ha hb y => by
        simp only [Set.mem_setOf_eq] at *
        rw [mul_assoc, ha, hb, mul_assoc]
      add_mem' := fun {a b} ha hb y => by
        simp only [Set.mem_setOf_eq] at *
        rw [add_mul, map_add, ha, hb, add_mul]
      algebraMap_mem' := fun a y => by
        rw [← Algebra.smul_def, map_smul, Algebra.smul_def] }
  have h1 : ∀ l : Fld P, (1 : k) ⊗ₜ[F] l ∈ S := by
    intro l
    have hl : l ∈ Algebra.adjoin E {alpha P} := by
      rw [show Algebra.adjoin E {alpha P} = ⊤ from AdjoinRoot.adjoinRoot_eq_top]
      exact Algebra.mem_top
    induction hl using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact hf
    | algebraMap e =>
      rw [← algBase_tmul]
      exact S.algebraMap_mem _
    | add x y _ _ hx hy =>
      rw [TensorProduct.tmul_add]
      exact S.add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [← mul_one (1 : k), ← Algebra.TensorProduct.tmul_mul_tmul]
      exact S.mul_mem hx hy
  have h2 : ∀ z, z ∈ S := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul a l =>
      have e : a ⊗ₜ[F] l = algebraMap (k ⊗[F] E) (k ⊗[F] Fld P) (a ⊗ₜ 1) * ((1 : k) ⊗ₜ l) := by
        rw [algBase_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_one, one_mul]
      rw [e]
      exact S.mul_mem (S.algebraMap_mem _) (h1 l)
    | add a b ha hb => exact S.add_mem ha hb
  exact h2 z y
