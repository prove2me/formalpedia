-- Prove2me | Definitions.hex_b4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagNilradicalFinrankAndAbsDetConj
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:30.576048+00:00
-- url     : https://prove2.me/theorems/b4eeae0c-faa6-55ad-be0c-d49491b509b6
-- title:
--   Flag Nilradical Finrank And Abs Det Conj
-- statement:
--   Definitions and structural lemmas for Flag Nilradical Finrank And Abs Det Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagNilradicalFinrankAndAbsDetConj.lean

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviMaxCompactClosedSubgroups
import Definitions.hex_7f.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetConjOnMatricesKillingIntoSubspaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
namespace GlobalTheory.FlagModulus
section Linear
variable {K A B C : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]
end Linear
variable {n : ℕ}
def homSub (P Q : Submodule ℂ (Fin n → ℂ)) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {X | (∀ y ∈ P, X *ᵥ y = 0) ∧ ∀ y, X *ᵥ y ∈ Q}
  add_mem' := fun {X Y} hX hY => ⟨fun y hy => by rw [Matrix.add_mulVec, hX.1 y hy, hY.1 y hy, add_zero],
    fun y => by rw [Matrix.add_mulVec]; exact Q.add_mem (hX.2 y) (hY.2 y)⟩
  zero_mem' := ⟨fun y _ => Matrix.zero_mulVec y, fun y => by rw [Matrix.zero_mulVec]; exact Q.zero_mem⟩
  smul_mem' := fun c X hX => ⟨fun y hy => by rw [Matrix.smul_mulVec, hX.1 y hy, smul_zero],
    fun y => by rw [Matrix.smul_mulVec]; exact Q.smul_mem c (hX.2 y)⟩
def twoSided (f g : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (LinearMap.mulRight ℂ g).comp (LinearMap.mulLeft ℂ f)
def killing (N : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (V : Submodule ℂ (Fin n → ℂ)) :
    Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) := N ⊓ homSub V ⊤
section Flag
variable {r : ℕ} {F : ℕ → Submodule ℂ (Fin n → ℂ)} {N : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)}
end Flag
end GlobalTheory.FlagModulus


