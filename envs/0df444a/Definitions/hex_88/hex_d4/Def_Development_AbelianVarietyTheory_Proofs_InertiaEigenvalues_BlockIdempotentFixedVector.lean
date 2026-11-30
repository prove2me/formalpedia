-- Prove2me | Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIdempotentFixedVector
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockIdempotentFixedVector
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:35:24.438195+00:00
-- url     : https://prove2.me/theorems/88d4b636-e2b8-5218-abbe-1c5df18675e4
-- title:
--   Block Idempotent Fixed Vector
-- statement:
--   Definitions and structural lemmas for Block Idempotent Fixed Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockIdempotentFixedVector.lean

import Mathlib
import Definitions.hex_69.hex_67.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoeffZeroNeOfMonicIrr
import Definitions.hex_3a.hex_4f.Def_Formalism_PadicSubsetSums_CentralIdempotents_HCDisjointO
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwoBlockEqZeroIff
import Definitions.hex_55.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabelOfParabolicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IrreducibleCountingLemmas.TYPES Formalism.L2.NT GlobalTheory.SerOSys
open Polynomial CategoryTheory
noncomputable section
namespace GlobalTheory.SerOSys.TwoMap
open GlobalTheory.GLp.ParLabel
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
abbrev T₀ : GL {i : Fin (a + b) // twoBlock (a + b) a i = 0} (ZMod g) ≃* GlobalTheory.GLq.Gn g a :=
  (glEquiv (ZMod g) (firstBlock a b).symm).symm
abbrev T₁ : GL {i : Fin (a + b) // twoBlock (a + b) a i = 1} (ZMod g) ≃* GlobalTheory.GLq.Gn g b :=
  (glEquiv (ZMod g) (secondBlock a b).symm).symm
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.SerOSys.TwoMap
namespace GlobalTheory.SerOSys.TwoMap
open GlobalTheory.GLp.ParLabel
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
  (τ₀ : FDRep ℂ (GL (Fin a) (ZMod g))) (τ₁ : FDRep ℂ (GL (Fin b) (ZMod g)))
def fnl (l₀ : (τ₀ : Type) →ₗ[ℂ] ℂ) (l₁ : (τ₁ : Type) →ₗ[ℂ] ℂ) :
    ∀ c : Fin 2, (twoRep τ₀ τ₁ c : Type) →ₗ[ℂ] ℂ
  | 0 => l₀
  | 1 => l₁
def pair (x₀ : (τ₀ : Type)) (x₁ : (τ₁ : Type)) : ∀ c : Fin 2, (twoRep τ₀ τ₁ c : Type)
  | 0 => x₀
  | 1 => x₁
variable {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GlobalTheory.GLq.Gn g (a + b)) V) (w : V)
def phi (l₀ : (τ₀ : Type) →ₗ[ℂ] ℂ) (l₁ : (τ₁ : Type) →ₗ[ℂ] ℂ) :
    PiTensorProduct ℂ (fun c => (twoRep τ₀ τ₁ c : Type)) →ₗ[ℂ] V :=
  PiTensorProduct.lift (∑ g₀ : GlobalTheory.GLq.Gn g a, ∑ g₁ : GlobalTheory.GLq.Gn g b,
    ((MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ).compLinearMap
      (fnl τ₀ τ₁ (l₀ ∘ₗ τ₀.ρ g₀⁻¹) (l₁ ∘ₗ τ₁.ρ g₁⁻¹))).smulRight (ρ (GlobalTheory.GLp.blk a b (a + b) g₀ g₁) w))
end GlobalTheory.SerOSys.TwoMap
namespace GlobalTheory.SerOSys.TwoMap
open GlobalTheory.GLp.ParLabel
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
  (τ₀ : FDRep ℂ (GL (Fin a) (ZMod g))) (τ₁ : FDRep ℂ (GL (Fin b) (ZMod g)))
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GlobalTheory.GLq.Gn g (a + b)) V) (w : V)
end GlobalTheory.SerOSys.TwoMap
namespace GlobalTheory.SerOSys.TwoMap
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}
variable (τ₀ : FDRep ℂ (GL (Fin a) (ZMod g))) (τ₁ : FDRep ℂ (GL (Fin b) (ZMod g)))
  {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GlobalTheory.GLq.Gn g (a + b)) V) (w : V)
end GlobalTheory.SerOSys.TwoMap


