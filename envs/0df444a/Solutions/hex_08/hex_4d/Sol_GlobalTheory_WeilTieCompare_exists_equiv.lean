-- Prove2me | solution 1 for GlobalTheory.WeilTieCompare.exists_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:06.504323+00:00
-- url     : https://prove2.me/submissions/dd784d26-1306-47cf-a6b2-408f94b44028

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_bb.Thm_GlobalTheory_WeilTieCompare_theta_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
namespace GlobalTheory.WeilTieCompare
theorem _root_.solution {A B V W : HSp D} {κ : WA A B ≃+ WA V W} {σ} (hκ : IsChange κ σ) {ψ : AddChar (AF D.host.F) ℂ}
    (hψ : Continuous ψ) {S : Type} [AddCommGroup S] [Module ℂ S] (ev : S →ₗ[ℂ] (WA V W → ℂ)) (hi : Function.Injective ev)
    (hr : Set.range ev = {f | IsThetaFun ψ V W f}) : ∃ E : S ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B, ∀ Φ, ev Φ ∘ κ = E Φ := by
  let L : S →ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B := LinearMap.codRestrict _ (LinearMap.funLeft ℂ ℂ κ ∘ₗ ev) fun Φ =>
    (theta_iff hκ hψ _).1 ((Set.ext_iff.1 hr _).1 ⟨Φ, rfl⟩)
  refine ⟨LinearEquiv.ofBijective L ⟨fun Φ Φ' h => hi (κ.surjective.injective_comp_right (congrArg Subtype.val h)),
    fun f => ?_⟩, fun _ => rfl⟩
  have e : ((f : WA A B → ℂ) ∘ κ.symm) ∘ κ = f := funext fun x => congrArg (f : WA A B → ℂ) (κ.symm_apply_apply x)
  obtain ⟨Φ, hΦ⟩ := (Set.ext_iff.1 hr _).2 ((theta_iff hκ hψ _).2 (e.symm ▸ f.2))
  exact ⟨Φ, Subtype.ext ((congrArg (· ∘ κ) hΦ).trans e)⟩
end GlobalTheory.WeilTieCompare
