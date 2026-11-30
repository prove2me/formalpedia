-- Prove2me | Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:56:30.332466+00:00
-- url     : https://prove2.me/theorems/c4bfe71d-f173-52d7-8442-f2fa1f731959
-- title:
--   Central Nil GL
-- statement:
--   Definitions and structural lemmas for Central Nil GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CentralNilGL.lean

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
namespace GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
def CentralNilGL (χ : Module.End ℂ (Sm E a) → ℂ) (N : ℕ) (φ : Sm E a) : Prop :=
  ∀ zs : List (Module.End ℂ (Sm E a)), zs.length = N → (∀ z ∈ zs, z ∈ Zalg E a) →
    zs.foldr (fun z f => z f - χ z • f) φ = 0
variable (E a) in

def formsGL (L : Subgroup (GL (Fin a) (Af E))) (W : Submodule ℂ (Kinf E a → ℂ)) (X : Set (Module.End ℂ (Sm E a) → ℂ))
    (N : ℕ) : Set (Sm E a) :=
  {φ | IsAutForm φ ∧ (∀ k ∈ L, finRep E a k φ = φ) ∧ (∀ g : GA E a, (fun k : Kinf E a => (cptRep E a k φ).1 g) ∈ W) ∧
    ∃ χ ∈ X, CentralNilGL χ N φ}
def CoreFiniteGL : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))),
    IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W →
      ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ,
        FiniteDimensional ℂ (Submodule.span ℂ (formsGL E a L W X N))
end GlobalTheory.HCF
end


