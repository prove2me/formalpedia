-- Prove2me | Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T08:52:42.194248+00:00
-- url     : https://prove2.me/theorems/068d0fda-84bf-4987-8224-9d4b9f592e4d
-- title:
--   Gl Block Finite Dim Module Structure
-- statement:
--   Definitions and structural lemmas for Gl Block Finite Dim Module Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
namespace GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
def root (a b : Ix p q) : Ix p q → ℚ := fun c => (if c = a then 1 else 0) - (if c = b then 1 else 0)
def pair (l μ : Ix p q → ℚ) : ℚ := ∑ x, l x * μ x
def Below (ν μ : Ix p q → ℚ) : Prop :=
  ∀ l : Ix p q → ℚ, (∀ a b, posC a b → l b < l a) → pair l ν < pair l μ
open Classical in

def rho (p q : ℕ) : Ix p q → ℚ :=
  fun x => ∑ c, ((if posC x c then 1 else 0) - (if posC c x then 1 else 0))
open Classical in

def casVal (μ : Ix p q → ℚ) : ℚ :=
  ∑ a, ∑ b, ((if a = b then μ a * μ a else 0) + (if posC a b then μ a - μ b else 0))
def unitK (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (a b : Ix p q) : Module.End ℂ V :=
  if sameBlock a b then act (Eab a b) else 0
def casK (act : Mat p q →ₗ[ℂ] Module.End ℂ V) : Module.End ℂ V :=
  ∑ a, ∑ b, unitK act a b * unitK act b a
def gen (act : Mat p q →ₗ[ℂ] Module.End ℂ V) (v : V) : Submodule ℂ V :=
  sInf {N | v ∈ N ∧ KStable act N}
end GlobalTheory.BlockReps


