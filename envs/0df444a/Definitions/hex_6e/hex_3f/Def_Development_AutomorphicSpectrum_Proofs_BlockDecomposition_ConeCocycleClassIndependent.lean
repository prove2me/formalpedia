-- Prove2me | Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:29.191157+00:00
-- url     : https://prove2.me/theorems/6e3fa8a7-8833-5d1d-b008-cb6b624d67b2
-- title:
--   Cone Cocycle Class Independent
-- statement:
--   Definitions and structural lemmas for Cone Cocycle Class Independent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeCocycleClassIndependent.lean

import Mathlib
import Definitions.hex_34.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_Precomp
import Definitions.hex_6e.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedLogMultiplicative
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.ConeZcls
section Gen
variable {X : Scheme.{0}} {D : E.LineData X}
def ub {A : Type} [CommRing A] (a b : Spec (CommRingCat.of A) ⟶ D.Y) (h : a ≫ D.f = b ≫ D.f) : A :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (D.u a b h : Γ(Spec (CommRingCat.of A), ⊤))
end Gen
section T
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
end T
section L
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Type 1} [Category.{0} C]
  {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
def eps (Λ Λ' : CLiftK g D) (v : ∀ c, (g.obj c).Bˣ) {c c' : C} (φ : c ⟶ c') : (g.obj c').Bˣ :=
  Λ'.w φ * Units.map (g.map φ).φ.toMonoidHom (v c) * (Λ.w φ)⁻¹ * (v c')⁻¹
def rr (Λ : CLiftK g D) {c₀ c₁ c₂ : C} (φ : c₀ ⟶ c₁) (ψ : c₁ ⟶ c₂) (χ : c₀ ⟶ c₂) : (g.obj c₂).Bˣ :=
  Units.map (g.map ψ).φ.toMonoidHom (Λ.w φ) * Λ.w ψ * (Λ.w χ)⁻¹
end L
section Log
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
end Log
section Main
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {C : Type 1} [Category.{0} C]
  {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
def ee (Λ Λ' : CLiftK g D) (v : ∀ c, (g.obj c).Bˣ) (s : ℕ) {c c' : C} (φ : c ⟶ c') : (g.obj c').B :=
  plogK (g.obj c').δ s (((eps Λ Λ' v φ : (g.obj c').Bˣ) : (g.obj c').B) - 1)
def eC (Λ Λ' : CLiftK g D) (v : ∀ c, (g.obj c).Bˣ) (s : ℕ) : CH.Cn (g ⋙ O (smFun X q)) 1 :=
  fun τ => (show (g.obj (τ.obj (Fin.last 1))).B from ee Λ Λ' v s (τ.map' 0 1))
end Main
end GlobalTheory.CompanionTheory.ConeZcls


