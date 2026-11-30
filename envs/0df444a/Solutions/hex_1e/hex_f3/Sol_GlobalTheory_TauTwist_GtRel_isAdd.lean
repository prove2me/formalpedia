-- Prove2me | solution 1 for GlobalTheory.TauTwist.GtRel.isAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:46:09.599523+00:00
-- url     : https://prove2.me/submissions/185fb2f5-d756-4114-923c-40d830abc308

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TauTwist
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.TorusExt
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {ψ : PsiFam D} {hψ : ∀ χ, (ψ χ).IsGen}
  {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
open GlobalTheory.TauTwist.GtRel
variable {g g₁ g₂ g₃ : GtPtF D F} {g' g₁' g₂' g₃' : GtPtF (withPsi D ψ hψ) F} {a a₁ a₂ a₃ : D.X → Fˣ}
namespace GlobalTheory.TauTwist.GtRel
theorem _root_.solution (h₁ : GtRel g₁ g₁' a₁) (h₂ : GtRel g₂ g₂' a₂) (h₃ : GtRel g₃ g₃' a₃) (ha : ∀ χ, a₃ χ = a₁ χ * a₂ χ)
    (h : g₁.IsAdd g₂ g₃) : g₁'.IsAdd g₂' g₃' := by
  obtain ⟨b, v⟩ := (isAdd_iff_val _ _ _).1 h
  refine (isAdd_iff_val _ _ _).2 ⟨h₃.1.trans (b.trans (congrArg₂ (· * ·) h₁.1 h₂.1).symm), fun χ y J hJ => ?_⟩
  have e₁ : charVal g₁' χ y J = _ := h₁.val χ _ hJ
  have e₂ : charVal g₂' χ y J = _ := h₂.val χ _ hJ
  have e₃ : charVal g₃' χ y J = _ := h₃.val χ _ hJ
  rw [e₁, e₂, e₃, h₁.1, h₂.1, ha, map_mul, _root_.mul_mul_mul_comm, _root_.mul_assoc]
  exact congrArg _ (v χ y J hJ)
end GlobalTheory.TauTwist.GtRel
