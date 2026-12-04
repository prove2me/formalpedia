-- Prove2me | solution 1 for GlobalTheory.PosOneIntegral.bilPos_iff_isPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:38.596786+00:00
-- url     : https://prove2.me/submissions/4a2870b3-b918-47c5-806a-a30938fc05f4

import Mathlib
import Definitions.hex_22.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ToOneSucc
import Definitions.hex_cb.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyCompSideMulEq
import Definitions.hex_75.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOfMemSB
import Definitions.hex_b1.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExDownExUpAndExUpExDown
import Definitions.hex_07.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientIntegralParabolicUnfolding
import Definitions.hex_7a.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLinearIsQuotIntTIntStatement
import Definitions.hex_43.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InvariantIntegralSuccPositionEqExchangeStatement
import Definitions.hex_aa.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilSourceActionAndSmoothStatement
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsQuotientInvariantIntegralExchangeToPositionOne
import Theorems.hex_b5.hex_34.Thm_GlobalTheory_PosOneIntegral_omRight_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks


attribute [local simp] GlobalTheory.PosOneIntegral.omRight_apply

set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.PosOne
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ IsFJ Represents)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO rescale)
noncomputable section
open GlobalTheory GlobalTheory.PosOneIntegral
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable {c : ℕ} {A : Type} [AddCommGroup A] [Module ℂ A]
namespace GlobalTheory.PosOneIntegral
theorem _root_.solution (ψ : AddChar k Circle) (μ : kˣ →* ℂˣ) (p : ℕ)
    (σ : Representation ℂ (GL (n ⊕ Fin c) k) A) (B : SB (Matrix n n' k) →ₗ[ℂ] A →ₗ[ℂ] ℂ) :
    BilPos ψ μ p σ B ↔ IsPos ψ p (omRight μ) σ B := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun g Ψ v => h2 g Ψ _ v rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun g Ψ Ψ₁ v hΨ => ?_⟩
    have : Ψ₁ = omRight μ g Ψ := Subtype.ext hΨ
    rw [this]
    exact h2 g Ψ v
end GlobalTheory.PosOneIntegral
