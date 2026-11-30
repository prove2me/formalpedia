-- Prove2me | Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:49:27.574172+00:00
-- url     : https://prove2.me/theorems/e537d4c6-321d-4ce7-a939-861a5e7bc230
-- title:
--   Span Eq Top Of Smul
-- statement:
--   Definitions and structural lemmas for Span Eq Top Of Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
namespace GlobalTheory.ModularLattice
section Rank
variable {R F V : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]
end Rank
section Lagrangian
variable {k : Type} [Field k] (τ : k →+* k) {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
end Lagrangian
section Lattices
variable {E : Type} [Field E] [NumberField E]
abbrev conjO (σ : E →+* E) : 𝓞 E →+* 𝓞 E := RingOfIntegers.mapRingHom σ
variable {d : ℕ}
def HasModular (h : (Fin d → E) → (Fin d → E) → E) (A : FractionalIdeal (𝓞 E)⁰ E) : Prop :=
  ∃ L : Submodule (𝓞 E) (Fin d → E), L.FG ∧ Submodule.span E (L : Set (Fin d → E)) = ⊤ ∧
    ∀ x, x ∈ L ↔ ∀ y ∈ L, h y x ∈ A
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}
end Lattices
end GlobalTheory.ModularLattice


