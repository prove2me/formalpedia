-- Prove2me | Definitions.hex_34.hex_6e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafRootPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T18:43:09.909048+00:00
-- url     : https://prove2.me/theorems/346e7eb9-b06b-5956-9cd5-96174c05782b
-- title:
--   Leaf Root Pf
-- statement:
--   Definitions and structural lemmas for Leaf Root Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRootPf.lean

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace LateralTheory.CohomologicalPurity.Hz
def LeafRootStd : Prop := ∀ (A : Type) [CommRing A] (I : Ideal A) (f : A[X]) (a : A), f.Monic → f.eval a ∈ I →
  IsUnit (Ideal.Quotient.mk I (f.derivative.eval a)) →
  ∃ (S : Type) (_ : CommRing S) (φ : A →+* S) (b : S), φ.Etale ∧
    (∃ r : S →+* A ⧸ I, r.comp φ = Ideal.Quotient.mk I) ∧ (∀ s : S, ∃ a' : A, s - φ a' ∈ I.map φ) ∧
    (f.map φ).IsRoot b ∧ b - φ a ∈ I.map φ ∧
    (∀ (B : Type) [CommRing B] (χ₁ χ₂ : S →+* B), χ₁.comp φ = χ₂.comp φ → χ₁ b = χ₂ b → χ₁ = χ₂) ∧
    (∀ (B : Type) [CommRing B] (ψ : A →+* B) (c : B), (f.map ψ).IsRoot c →
      IsUnit ((f.derivative.map ψ).eval c) → IsUnit (((f /ₘ (X - C a)).map ψ).eval c) →
      ∃ χ : S →+* B, χ.comp φ = ψ ∧ χ b = c)
def LeafRootHens : Prop := ∀ (A B : Type) [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B), HenselianRing B J →
  ∀ (ψ : A →+* B), I ≤ J.comap ψ → ∀ (f : A[X]) (a : A), f.Monic → f.eval a ∈ I →
  IsUnit (Ideal.Quotient.mk I (f.derivative.eval a)) →
  ∃ c : B, (f.map ψ).IsRoot c ∧ c - ψ a ∈ J ∧ IsUnit ((f.derivative.map ψ).eval c) ∧
    IsUnit (((f /ₘ (X - C a)).map ψ).eval c) ∧ ∀ c' : B, (f.map ψ).IsRoot c' → c' - ψ a ∈ J → c' = c
end LateralTheory.CohomologicalPurity.Hz


