-- Prove2me | solution 1 for GlobalTheory.TauTwist.QkRel.equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:57:45.522103+00:00
-- url     : https://prove2.me/submissions/7dbe5874-8d5a-4461-9fb6-d0bd6d4822a4

import Mathlib
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_22.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_QkRelQkScaleEquiv
import Theorems.hex_1e.hex_f3.Thm_GlobalTheory_TauTwist_GtRel_isAdd
import Theorems.hex_7d.hex_31.Thm_GlobalTheory_TauTwist_IsScalarForm_nsmul_left
import Theorems.hex_be.hex_f9.Thm_GlobalTheory_TauTwist_IsScalarForm_pow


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
variable {O : Type} [CommRing O] [StarRing O] [Module O D.X] {w : O} {t : D.X → D.X → (FractionRing R)ˣ} {k : ℕ}
  {r : D.X → D.X → Fˣ}
variable (hw : w + star w = 1) (ht : IsScalarForm O t) (hq : PsiRel D ψ fun y => t y (w • y)) (hr : IsRootForm O k t r)
open GlobalTheory.TauTwist.QkRel
variable {p₁ p₂ p₃ : QkPt D F k} {p₁' p₂' p₃' : QkPt (withPsi D ψ hψ) F k}
include hw ht hq hr
namespace GlobalTheory.TauTwist.QkRel
theorem _root_.solution (h₁ : QkRel r p₁ p₁') (h₂ : QkRel r p₂ p₂') (h : QkPt.Equiv D F p₁ p₂) :
    QkPt.Equiv (withPsi D ψ hψ) F p₁' p₂' := by
  obtain ⟨z, hy, g, hι, hg⟩ := h
  have e := gtRel_gtScale (hψ := hψ) g (fun χ => r z χ ^ k) ((hr.1.pow k).add_right z)
  refine ⟨z, h₂.1.trans (hy.trans (congrArg (· + k • z) h₁.1.symm)), _,
    e.isIota hq (ht.refine_add hw z) (hr.2 z) hι, h₁.2.isAdd e h₂.2 (fun χ => ?_) hg⟩
  rw [hy, hr.1.add_left, hr.1.nsmul_left]
end GlobalTheory.TauTwist.QkRel
