-- Prove2me | Definitions.hex_ba.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_FormsFiniteness_FormsFiniteAlt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:59:59.591426+00:00
-- url     : https://prove2.me/theorems/ba24fdeb-0f4f-54a2-989a-9851b6f02de1
-- title:
--   Forms Finite Alt
-- statement:
--   Definitions and structural lemmas for Forms Finite Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/FormsFiniteness/FormsFiniteAlt.lean

import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.V.Af.Fin
def AlgMod {M : Type} [AddCommGroup M] [Module ℂ M] (S N : Submodule ℂ M) (T : Module.End ℂ M) : Prop :=
  ∃ p : Polynomial ℂ, p.Monic ∧ ∀ x ∈ S, Polynomial.aeval T p x ∈ N
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Growth (S : Submodule ℂ (archSmooth K n)) : Prop := ∀ φ ∈ S, HasModerateGrowth φ.1
def Level (S : Submodule ℂ (archSmooth K n)) : Prop :=
  ∃ L : Subgroup (AdelicGLn.FiniteAdelicGL K n), IsOpen (L : Set (AdelicGLn.FiniteAdelicGL K n)) ∧
    ∀ φ ∈ S, ∀ u ∈ L, ∀ g, φ.1 (g * finEmb K n u) = φ.1 g
def Types (S : Submodule ℂ (archSmooth K n)) : Prop :=
  ∃ V : Submodule ℂ (archCompact K n → ℂ), FiniteDimensional ℂ V ∧ (∀ f ∈ V, ∀ k', (fun k => f (k * k')) ∈ V) ∧
    ∀ φ ∈ S, ∀ g, (fun k : archCompact K n => φ.1 (g * infEmb K n k.1)) ∈ V
def Centre (S : Submodule ℂ (archSmooth K n)) : Prop :=
  ∀ z ∈ (isExpLieAlgebra K n).centerU, AlgMod S ⊥ (uAction z)
structure Bdd (S : Submodule ℂ (archSmooth K n)) : Prop where
  left : ∀ φ ∈ S, IsLeftInvariant φ.1
  growth : Growth S
  level : Level S
  types : Types S
  centre : Centre S
variable (K n) in

def FinAt : Prop := ∀ S : Submodule ℂ (archSmooth K n), Bdd S → FiniteDimensional ℂ S
def FormsFinite : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), FinAt K n
end UpperTheory.V.Af.Fin


