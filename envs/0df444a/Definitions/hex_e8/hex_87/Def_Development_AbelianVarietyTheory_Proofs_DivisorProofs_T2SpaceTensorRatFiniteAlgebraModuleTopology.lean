-- Prove2me | Definitions.hex_e8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceTensorRatFiniteAlgebraModuleTopology
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:59:50.794574+00:00
-- url     : https://prove2.me/theorems/e887eeb5-ecb2-5503-829d-6347f9fb5551
-- title:
--   T2 Space Tensor Rat Finite Algebra Module Topology
-- statement:
--   Definitions and structural lemmas for T2 Space Tensor Rat Finite Algebra Module Topology, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/T2SpaceTensorRatFiniteAlgebraModuleTopology.lean

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk


set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct RestrictedProduct
namespace GlobalTheory.LKTrip
namespace LevelExists
def rp {p : ℕ} (x : AfP p) : Πʳ v : AwayP p, [v.1.adicCompletion ℚ, v.1.adicCompletionIntegers ℚ] := x
def intAfP (p : ℕ) : Subring (AfP p) where
  carrier := {x | ∀ v : AwayP p, (rp x).1 v ∈ v.1.adicCompletionIntegers ℚ}
  mul_mem' := by intro a b ha hb v; exact mul_mem (ha v) (hb v)
  one_mem' := by intro v; exact one_mem _
  add_mem' := by intro a b ha hb v; exact add_mem (ha v) (hb v)
  zero_mem' := by intro v; exact zero_mem _
  neg_mem' := by intro a ha v; exact neg_mem (ha v)
end LevelExists
namespace LevelExists
section Tensor
variable (R : Type) [CommRing R] [Algebra ℚ R] [TopologicalSpace R] [IsTopologicalRing R]
  (F : Type) [Field F] [NumberField F]
def tensorInt (O : Subring R) : Subring (R ⊗[ℚ] F) where
  carrier := {x | ∀ i j, Algebra.leftMulMatrix (Algebra.TensorProduct.basis R (Module.finBasis ℚ F)) x i j ∈ O}
  mul_mem' := by
    intro x y hx hy i j
    simp only [Set.mem_setOf_eq, map_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hx i k) (hy k j)
  one_mem' := by
    intro i j
    simp only [Set.mem_setOf_eq, map_one, Matrix.one_apply]
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' := by
    intro x y hx hy i j
    simp only [Set.mem_setOf_eq, map_add, Matrix.add_apply]
    exact add_mem (hx i j) (hy i j)
  zero_mem' := by intro i j; simp
  neg_mem' := by
    intro x hx i j
    simp only [Set.mem_setOf_eq, map_neg, Matrix.neg_apply]
    exact neg_mem (hx i j)
def mulMatAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] :
    R ⊗[ℚ] A →ₐ[R] Matrix (Fin (Module.finrank ℚ A)) (Fin (Module.finrank ℚ A)) R :=
  (LinearMap.toMatrixAlgEquiv (Algebra.TensorProduct.basis R (Module.finBasis ℚ A))).toAlgHom.comp
    (Algebra.lmul R (R ⊗[ℚ] A))
def tensorIntAlg (A : Type) [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (O : Subring R) : Subring (R ⊗[ℚ] A) where
  carrier := {x | ∀ i j, mulMatAlg R A x i j ∈ O}
  mul_mem' := by
    intro x y hx hy i j
    simp only [Set.mem_setOf_eq, map_mul, Matrix.mul_apply]
    exact sum_mem fun k _ ↦ mul_mem (hx i k) (hy k j)
  one_mem' := by
    intro i j
    simp only [Set.mem_setOf_eq, map_one, Matrix.one_apply]
    split_ifs
    · exact O.one_mem
    · exact O.zero_mem
  add_mem' := by
    intro x y hx hy i j
    simp only [Set.mem_setOf_eq, map_add, Matrix.add_apply]
    exact add_mem (hx i j) (hy i j)
  zero_mem' := by intro i j; simp
  neg_mem' := by
    intro x hx i j
    simp only [Set.mem_setOf_eq, map_neg, Matrix.neg_apply]
    exact neg_mem (hx i j)
end Tensor
end LevelExists
namespace LevelExists
section Entries
variable {S : Type} [CommRing S] {n : ℕ}
def EntriesIn (n : ℕ) (P : Subring S) : Set (Matrix (Fin n) (Fin n) S) := {M | ∀ i j, M i j ∈ P}
end Entries
variable {p : ℕ} [Fact p.Prime]
def stdLevel (G : HTGroup p) (O : Subring (AfP p)) (P : Subring (AfP p ⊗[ℚ] G.C)) : Subgroup G.GAf where
  carrier := {x | ((((x.1.1 : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C) ∈ P ∧
      (((x.1.1⁻¹ : (AfP p ⊗[ℚ] G.C)ˣ)) : AfP p ⊗[ℚ] G.C) ∈ P) ∧
      (((x.1.2 : (AfP p)ˣ) : AfP p) ∈ O ∧ (((x.1.2⁻¹ : (AfP p)ˣ)) : AfP p) ∈ O))}
  mul_mem' := by
    rintro x y ⟨⟨hx1, hx2⟩, hx3, hx4⟩ ⟨⟨hy1, hy2⟩, hy3, hy4⟩
    exact ⟨⟨mul_mem hx1 hy1, mul_mem hy2 hx2⟩, mul_mem hx3 hy3, mul_mem hy4 hx4⟩
  one_mem' := ⟨⟨P.one_mem, P.one_mem⟩, O.one_mem, O.one_mem⟩
  inv_mem' := by
    rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩
    exact ⟨⟨hx2, hx1⟩, hx4, hx3⟩
end LevelExists
end GlobalTheory.LKTrip


