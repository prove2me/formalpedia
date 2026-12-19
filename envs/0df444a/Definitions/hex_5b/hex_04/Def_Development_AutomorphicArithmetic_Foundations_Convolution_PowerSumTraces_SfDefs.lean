-- Prove2me | Definitions.hex_5b.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SfDefs
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SfDefs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:33:11.910517+00:00
-- url     : https://prove2.me/theorems/5b04989e-0d58-503a-af5b-252866718b50
-- title:
--   Sf Defs
-- statement:
--   Definitions and structural lemmas for Sf Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SfDefs.lean

import Mathlib
import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.C.Sf
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Type} [AddCommGroup S] [Module ℂ S]
def fixU (π : UnitaryRep G H) (U : Subgroup G) : Submodule ℂ H where
  carrier := {v | ∀ u ∈ U, π u v = v}
  add_mem' {a b} ha hb u hu := by rw [map_add, ha u hu, hb u hu]
  zero_mem' u _ := map_zero _
  smul_mem' c v hv u hu := by rw [map_smul, hv u hu]
structure Eqv (τ : Representation ℂ G S) (π : UnitaryRep G H) (D : Submodule ℂ H) (f : S →ₗ[ℂ] H) : Prop where
  mem : ∀ x, f x ∈ D
  map : ∀ g x, f (τ g x) = π g (f x)
def spanAll (τ : Representation ℂ G S) (π : UnitaryRep G H) (D : Submodule ℂ H) : Submodule ℂ H :=
  Submodule.span ℂ {y | ∃ f, Eqv τ π D f ∧ ∃ x, y = f x}
def spanFix (τ : Representation ℂ G S) (π : UnitaryRep G H) (D : Submodule ℂ H) (U : Subgroup G) : Submodule ℂ H :=
  Submodule.span ℂ {y | ∃ f, Eqv τ π D f ∧ ∃ x ∈ fixedVectors τ U, y = f x}
def IsOp [MeasurableSpace G] (π : UnitaryRep G H) (m : MeasureTheory.Measure G) (φ : G → ℂ) (T : H →L[ℂ] H) : Prop :=
  ∀ u v : H, ⟪u, T v⟫_ℂ = ∫ g, φ g * ⟪u, π g v⟫_ℂ ∂m
end UpperTheory.ConvolutionTheory.C.Sf


