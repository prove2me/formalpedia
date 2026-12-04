-- Prove2me | Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:47:44.63815+00:00
-- url     : https://prove2.me/theorems/9f1983d0-3b79-51d3-a374-999856f25260
-- title:
--   Blowup Sequence Flat Descent
-- statement:
--   Definitions and structural lemmas for Blowup Sequence Flat Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BlowupSequenceFlatDescent.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_f1.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IdealSheafFlatComapInjective
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
variable {W Y : Scheme.{u}}
structure CompatibleBaseIsoAt (t₁ t₂ : SequenceOfBlowups W) (s₁ s₂ : SequenceOfBlowups Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)) (i : ℕ) where
  iso : s₁.schemeAt i ≅ s₂.schemeAt i
  compat : ∀ hi : i ≤ L, γ₁ i hi ≫ iso.hom = (φ i hi).hom ≫ γ₂ i hi
structure BlowupDescentData (g : W ⟶ Y) (t₁ t₂ : SequenceOfBlowups W) (s₁ s₂ : SequenceOfBlowups Y) (L : ℕ)
    (γ₁ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ⟶ s₁.schemeAt i))
    (γ₂ : ∀ i : ℕ, i ≤ L → (t₂.schemeAt i ⟶ s₂.schemeAt i))
    (φ : ∀ i : ℕ, i ≤ L → (t₁.schemeAt i ≅ t₂.schemeAt i)) : Prop where
  isBlowup_s₁ : ∀ i : ℕ, i < L → Blowup.IsBlowupAlongIdealSheaf (s₁.transitionMapSucc i) (s₁.center i)
  isBlowup_s₂ : ∀ i : ℕ, i < L → Blowup.IsBlowupAlongIdealSheaf (s₂.transitionMapSucc i) (s₂.center i)
  center_t₁ : ∀ i : ℕ, ∀ hi : i < L, t₁.center i = (s₁.center i).comap (γ₁ i hi.le)
  center_t₂ : ∀ i : ℕ, ∀ hi : i < L, t₂.center i = (s₂.center i).comap (γ₂ i hi.le)
  flat_γ₁ : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Flat (γ₁ i hi)
  pullback_γ₁ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₁ (i + 1) hi) (t₁.transitionMapSucc i) (s₁.transitionMapSucc i) (γ₁ i hi.le)
  pullback_γ₂ : ∀ i : ℕ, ∀ hi : i < L,
    IsPullback (γ₂ (i + 1) hi) (t₂.transitionMapSucc i) (s₂.transitionMapSucc i) (γ₂ i hi.le)
  zero_γ₁ : γ₁ 0 (Nat.zero_le _) ≫ s₁.isoZero.hom = t₁.isoZero.hom ≫ g
  zero_γ₂ : γ₂ 0 (Nat.zero_le _) ≫ s₂.isoZero.hom = t₂.isoZero.hom ≫ g
  surjective_γ₁ : ∀ i : ℕ, ∀ hi : i ≤ L, AlgebraicGeometry.Surjective (γ₁ i hi)
  isBlowup_t₁ : ∀ i : ℕ, i < L → Blowup.IsBlowupAlongIdealSheaf (t₁.transitionMapSucc i) (t₁.center i)
  center_φ : ∀ i : ℕ, ∀ hi : i < L, (t₂.center i).comap (φ i hi.le).hom = t₁.center i
  zero_φ : (φ 0 (Nat.zero_le _)).hom ≫ t₂.isoZero.hom = t₁.isoZero.hom
  step_φ : ∀ i : ℕ, ∀ hi : i < L,
    (φ (i + 1) hi).hom ≫ t₂.transitionMapSucc i = t₁.transitionMapSucc i ≫ (φ i hi.le).hom
def isoFamilyOfZero {A B : ℕ → Scheme.{u}} (x : A 0 ≅ B 0) (i : ℕ) (hi : i ≤ 0) : A i ≅ B i :=
  Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j)) (Nat.le_zero.mp hi)) x
def extendIsoFamilySucc {A B : ℕ → Scheme.{u}} (N : ℕ) (e : ∀ i : ℕ, i ≤ N → (A i ≅ B i))
    (x : A (N + 1) ≅ B (N + 1)) (i : ℕ) (hi : i ≤ N + 1) : A i ≅ B i :=
  if h : i ≤ N then e i h
  else Eq.mpr (congrArg (fun j : ℕ => (A j ≅ B j))
    (Nat.le_antisymm hi (Nat.not_le.mp h))) x
end FunctorialResolution.EmbeddedResolution
end


