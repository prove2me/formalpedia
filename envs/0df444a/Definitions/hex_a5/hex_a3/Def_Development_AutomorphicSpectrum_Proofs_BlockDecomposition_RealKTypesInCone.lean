-- Prove2me | Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:27:25.78377+00:00
-- url     : https://prove2.me/theorems/a5a39695-5895-54b8-a099-f4faeb7ddd62
-- title:
--   Real KTypes In Cone
-- statement:
--   Definitions and structural lemmas for Real KTypes In Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealKTypesInCone.lean

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
section Generic
variable {n : ℕ} {Y X : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
end Generic
section Sum
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
def dsum : (Module.End ℂ V × Module.End ℂ W) →ₐ[ℂ] Module.End ℂ (WithLp 2 (V × W)) :=
  ((WithLp.linearEquiv 2 ℂ (V × W)).symm.conjAlgEquiv ℂ).toAlgHom.comp (LinearMap.prodMapAlgHom ℂ V W)
def sumF (E : Fin n → Fin n → Module.End ℂ V) (F : Fin n → Fin n → Module.End ℂ W) :
    Fin n → Fin n → Module.End ℂ (WithLp 2 (V × W)) := fun a b => dsum (E a b, F a b)
def pairAlg (E1 E2 : Fin n → Fin n → Module.End ℂ V) (F1 F2 : Fin n → Fin n → Module.End ℂ W) :
    Subalgebra ℂ (Module.End ℂ V × Module.End ℂ W) :=
  Algebra.adjoin ℂ {x | ∃ a b, x = (E1 a b, F1 a b) ∨ x = (E2 a b, F2 a b)}
section PairAlg
variable {E1 E2 : Fin n → Fin n → Module.End ℂ V} {F1 F2 : Fin n → Fin n → Module.End ℂ W}
end PairAlg
def genN (A : Subalgebra ℂ (Module.End ℂ V × Module.End ℂ W)) (z : 𝐘) : Submodule ℂ 𝐘 where
  carrier := {y | ∃ p ∈ A, dsum p z = y}
  add_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, add_mem hp hq, by rw [map_add, LinearMap.add_apply]⟩
  zero_mem' := ⟨0, zero_mem _, by rw [map_zero, LinearMap.zero_apply]⟩
  smul_mem' := by
    rintro c _ ⟨p, hp, rfl⟩
    exact ⟨c • p, A.smul_mem hp c, by rw [map_smul, LinearMap.smul_apply]⟩
def sndL : 𝐘 →ₗ[ℂ] W := LinearMap.snd ℂ V W ∘ₗ (WithLp.linearEquiv 2 ℂ (V × W)).toLinearMap
def fstL : 𝐘 →ₗ[ℂ] V := LinearMap.fst ℂ V W ∘ₗ (WithLp.linearEquiv 2 ℂ (V × W)).toLinearMap
end Sum
end GlobalTheory.CompanionTheory.KTypeCone


