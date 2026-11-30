-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.BI.card_isoT_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:11:17.419281+00:00
-- url     : https://prove2.me/submissions/208bf89a-e1ff-484c-bc08-a3a8a5ab77ee

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {A₁ A₂ B₁ B₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
  {a₁ : A₁} {a₂ : A₂} {b₁ : B₁} {b₂ : B₂} {la₁ : A₁ →ₗ[R] Qt R} {la₂ : A₂ →ₗ[R] Qt R}
  {lb₁ : B₁ →ₗ[R] Qt R} {lb₂ : B₂ →ₗ[R] Qt R}
namespace Formalism.L2.SG.Pf.PCount.BI
theorem _root_.solution (θ₁ : IsoT R a₁ b₁ la₁ lb₁) (θ₂ : IsoT R a₂ b₂ la₂ lb₂) :
    Nat.card (IsoT R a₁ a₂ la₁ la₂) = Nat.card (IsoT R b₁ b₂ lb₁ lb₂) := by
  obtain ⟨t₁, ht₁, hl₁⟩ := θ₁
  obtain ⟨t₂, ht₂, hl₂⟩ := θ₂
  exact Nat.card_congr
    { toFun := fun φ => ⟨(t₁.symm.trans φ.1).trans t₂,
        by
          have h : t₁.symm b₁ = a₁ := by
            rw [LinearEquiv.symm_apply_eq]
            exact ht₁.symm
          show t₂ (φ.1 (t₁.symm b₁)) = b₂
          rw [h, φ.2.1, ht₂],
        fun v => by
          show lb₂ (t₂ (φ.1 (t₁.symm v))) = lb₁ v
          rw [hl₂, φ.2.2, ← hl₁, LinearEquiv.apply_symm_apply]⟩
      invFun := fun ψ => ⟨(t₁.trans ψ.1).trans t₂.symm,
        by
          show t₂.symm (ψ.1 (t₁ a₁)) = a₂
          rw [ht₁, ψ.2.1, LinearEquiv.symm_apply_eq]
          exact ht₂.symm,
        fun v => by
          show la₂ (t₂.symm (ψ.1 (t₁ v))) = la₁ v
          rw [← hl₂, LinearEquiv.apply_symm_apply, ψ.2.2, hl₁]⟩
      left_inv := fun φ => Subtype.ext (LinearEquiv.ext fun v => by
        show t₂.symm (t₂ (φ.1 (t₁.symm (t₁ v)))) = φ.1 v
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply])
      right_inv := fun ψ => Subtype.ext (LinearEquiv.ext fun v => by
        show t₂ (t₂.symm (ψ.1 (t₁ (t₁.symm v)))) = ψ.1 v
        rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) }
end Formalism.L2.SG.Pf.PCount.BI
