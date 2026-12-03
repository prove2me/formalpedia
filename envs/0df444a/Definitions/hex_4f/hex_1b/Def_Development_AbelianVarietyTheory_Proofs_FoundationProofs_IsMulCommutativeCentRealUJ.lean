-- Prove2me | Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T08:17:19.629932+00:00
-- url     : https://prove2.me/theorems/4f1b7ca7-f866-5598-879f-6d2d6d17fce7
-- title:
--   Is Mul Commutative Cent Real UJ
-- statement:
--   Definitions and structural lemmas for Is Mul Commutative Cent Real UJ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsMulCommutativeCentRealUJ.lean

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_33.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SecondCountableAndT2LocalField
import Definitions.hex_68.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeftMulMatrixTransfer
import Definitions.hex_c7.hex_06.Def_Formalism_RealPlaceAnalysis_InstMeasurableSpaceUJ
import Theorems.hex_d6.hex_d6.Thm_GlobalTheory_ClassParam_exists_cyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Matrix Polynomial GlobalTheory.AdelicU NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.ClassParam (krylov exists_cyclic)
open Formalism.UG (cT IsHerm cT_mul cT_one)
open scoped TensorProduct Topology
noncomputable section
namespace GlobalTheory.Orb
section Cyclic
variable {A : Type} [CommRing A] {r : ℕ}
def companionMat (r : ℕ) (P : A[X]) : Matrix (Fin r) (Fin r) A :=
  Matrix.of fun i j => (X ^ ((j : ℕ) + 1) %ₘ P).coeff i
variable {n : Type} [Fintype n] [DecidableEq n]
end Cyclic
section Sqrt
variable {k : Type} [NontriviallyNormedField k] [CompleteSpace k]
variable (k) {R : Type} [Ring R] [Algebra k R] [TopologicalSpace R] [IsTopologicalRing R] [ContinuousSMul k R] [T2Space R]
  [FiniteDimensional k R]
end Sqrt
section Cent
variable {A n H : Type} [CommRing A] [IsArtinianRing A] [Fintype n] [DecidableEq n] [Group H]
end Cent
section Classes
variable {A n : Type} [CommRing A] [IsArtinianRing A] [Fintype n] [DecidableEq n]
variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
end Classes
section Unitary
variable (k : Type) [NontriviallyNormedField k] [CompleteSpace k] {A n : Type} [CommRing A] [Algebra k A]
  [FiniteDimensional k A] [TopologicalSpace A] [IsTopologicalRing A] [ContinuousSMul k A] [T2Space A]
  [Fintype n] [DecidableEq n] {σ : A →+* A} {J : Matrix n n A}
end Unitary
section Points
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {m : ℕ} {J : Matrix (Fin m) (Fin m) E}
end Points
def IsRegClosed {H : Type} [Group H] [TopologicalSpace H] (g : H) : Prop :=
  IsMulCommutative (cent g) ∧
    (∀ [MeasurableSpace H] (dt : Measure (cent g)) [dt.IsMulLeftInvariant], dt.IsMulRightInvariant) ∧
    IsClosed (range fun x : H => x⁻¹ * g * x) ∧ IsProperOrbit (cent g) g
end GlobalTheory.Orb


