-- Prove2me | solution 1 for GlobalTheory.SmGL.StagesTwo.stage_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:08:22.728175+00:00
-- url     : https://prove2.me/submissions/bb46d165-1d2a-4f8f-963d-c5f3571700dd

import Mathlib
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_a9.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InductionInStagesTwoFactorsEquiv
import Theorems.hex_ab.hex_aa.Thm_GlobalTheory_SmGL_StagesTwo_deltaHalf_lex
import Theorems.hex_bd.hex_d9.Thm_GlobalTheory_SmGL_StagesTwo_parab_lex_le
import Theorems.hex_7a.hex_3e.Thm_GlobalTheory_SmGL_StagesTwo_mem_parab_lex_iff
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_f4.hex_90.Thm_GlobalTheory_SmGL_MultiIrr_exists_parab_mul
import Theorems.hex_2f.hex_6a.Thm_GlobalTheory_SmGL_MultiIrr_smInd_stages
import Theorems.hex_dd.hex_92.Thm_GlobalTheory_SmGL_continuous_leviEmb
import Theorems.hex_44.hex_d9.Thm_GlobalTheory_SmGL_continuous_leviTwo
import Theorems.hex_a7.hex_2b.Thm_GlobalTheory_SmGL_deltaHalf_two
import Theorems.hex_47.hex_d0.Thm_GlobalTheory_SmGL_det_leviEmb
import Theorems.hex_f3.hex_4a.Thm_GlobalTheory_SmGL_det_parab
import Theorems.hex_d8.hex_a8.Thm_GlobalTheory_SmGL_isSmoothChar_deltaHalf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.StagesTwo
open GlobalTheory.SmGL.MultiIrr
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {β₀ β₁ : Type} [Fintype β₀] [LinearOrder β₀] [Fintype β₁] [LinearOrder β₁]
  {m : β₀ ⊕ₗ β₁ → Type} [∀ c, Fintype (m c)] [∀ c, DecidableEq (m c)]
  {a b n V W U : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype n] [DecidableEq n]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL.StagesTwo
theorem _root_.solution (E : (Σ c, m c) ≃ n) (h : a ⊕ b ≃ n) (ψ₀ : (Σ i, m (toLex (Sum.inl i))) ≃ a)
    (ψ₁ : (Σ j, m (toLex (Sum.inr j))) ≃ b)
    (h0 : ∀ i x, h (.inl (ψ₀ ⟨i, x⟩)) = E ⟨toLex (.inl i), x⟩)
    (h1 : ∀ j x, h (.inr (ψ₁ ⟨j, x⟩)) = E ⟨toLex (.inr j), x⟩)
    (ρ₀ : Representation ℂ (Levi k fun i => m (toLex (Sum.inl i))) V)
    (ρ₁ : Representation ℂ (Levi k fun j => m (toLex (Sum.inr j))) W) (σ : Representation ℂ (Levi k m) U)
    (κ : V ⊗[ℂ] W ≃ₗ[ℂ] U)
    (hκ : ∀ g x, σ g (κ x) = κ (TensorProduct.map (ρ₀ fun i => g (toLex (.inl i)))
      (ρ₁ fun j => g (toLex (.inr j))) x)) :
    Nonempty ((smInd (mid k h ψ₁) (midRep k h ψ₁ ρ₁ (parInd ψ₀ ρ₀))).Equiv (parInd E σ)) := by
  have hle := parab_lex_le (k := k) E h ψ₀ ψ₁ h0 h1
  have hmem := mem_parab_lex_iff (k := k) E h ψ₀ ψ₁ h0 h1
  have eb : ∀ x : GL a k, blocks k h ⟨emb₂ k h (x, 1), leviEmb_mem_parab k _ _⟩ = (x, 1) := fun x =>
    (leviTwo k a b).symm_apply_eq.2 (leviProj_leviEmb k _ _)
  have hj : ∀ x : GL a k, (emb₂ k h).comp (MonoidHom.inl _ _) x ∈ mid k h ψ₁ := fun x =>
    (coe_mem_mid k h ψ₁ ⟨_, leviEmb_mem_parab k _ _⟩).2 (by
      show (blocks k h ⟨emb₂ k h (x, 1), leviEmb_mem_parab k _ _⟩).2 ∈ parab k ψ₁
      rw [eb]; exact one_mem _)
  let j := ((emb₂ k h).comp (MonoidHom.inl _ _)).codRestrict (mid k h ψ₁) hj
  refine smInd_stages (P' := parab k ψ₀) (ρ := (twist ρ₀ (deltaHalf k _)).comp (leviProj k ψ₀))
    (fun g hg => (coe_mem_mid k h ψ₁ ⟨g, hle hg⟩).2 ((hmem ⟨g, hle hg⟩).1 hg).2) (midProj k h ψ₁) j ?_
    (fun x => ?_) (fun q => ?_) SplitFlip.isCompact_KO (fun x => exists_parab_mul _ x) (midChar k ψ₁) ?_ ρ₁ _
    ((TensorProduct.comm ℂ W V).trans κ) (fun q h1' h2 x => ?_) _ fun q x => rfl
  · exact (continuous_leviEmb k _).comp ((continuous_leviTwo k).comp (Continuous.prodMk_left 1))
  · have e := eb x
    refine Prod.ext ?_ ?_
    · show leviProj k ψ₁ (midSnd k h ψ₁ (j x)) = 1
      have : midSnd k h ψ₁ (j x) = 1 := Subtype.ext (congrArg Prod.snd e)
      rw [this, map_one]
    · exact congrArg Prod.fst e
  · exact (hmem (midIncl k h ψ₁ q)).trans (and_iff_left ((coe_mem_mid k h ψ₁ _).1 q.2))
  · have hs : IsSmoothChar (((deltaHalf k _).comp (leviTwo k a b).toMonoidHom).comp (MonoidHom.inl _ _)) :=
      ((isSmoothChar_deltaHalf k).comp _ (continuous_leviTwo k)).comp _ (Continuous.prodMk_left 1)
    filter_upwards [hs.mem_nhds (one_mem _)] with u hu
    have := MonoidHom.mem_ker.1 hu
    show deltaHalf k _ (leviTwo k a b (u, leviEmb k ψ₁ 1)) * deltaHalf k _ 1 = 1
    rw [map_one, map_one, mul_one]
    exact this
  · let g := leviProj k E ⟨q, h1'⟩
    have e0 : leviProj k ψ₀ ⟨(midProj k h ψ₁ q).2, h2⟩ = fun i => g (toLex (.inl i)) :=
      funext fun i => Units.ext (Matrix.ext fun x y => by
        show (q : GL n k).val (h (.inl (ψ₀ ⟨i, x⟩))) (h (.inl (ψ₀ ⟨i, y⟩))) = (q : GL n k).val (E ⟨_, x⟩) (E ⟨_, y⟩)
        rw [h0, h0])
    have e1 : (midProj k h ψ₁ q).1 = fun j => g (toLex (.inr j)) :=
      funext fun j => Units.ext (Matrix.ext fun x y => by
        show (q : GL n k).val (h (.inr (ψ₁ ⟨j, x⟩))) (h (.inr (ψ₁ ⟨j, y⟩))) = (q : GL n k).val (E ⟨_, x⟩) (E ⟨_, y⟩)
        rw [h1, h1])
    have e2 : GeneralLinearGroup.det (midProj k h ψ₁ q).2 = ∏ i, GeneralLinearGroup.det (g (toLex (.inl i))) := by
      have := det_parab k ψ₀ ⟨_, h2⟩
      rwa [e0] at this
    have e3 : midChar k ψ₁ (midProj k h ψ₁ q) =
        absPow k ((Fintype.card b : ℂ) / 2) (GeneralLinearGroup.det (midProj k h ψ₁ q).2) *
        absPow k (-(Fintype.card a : ℂ) / 2) (GeneralLinearGroup.det (leviEmb k ψ₁ (midProj k h ψ₁ q).1)) *
        deltaHalf k _ (midProj k h ψ₁ q).1 := by
      show deltaHalf k (Two a b) (leviTwo k a b ((midProj k h ψ₁ q).2, leviEmb k ψ₁ (midProj k h ψ₁ q).1)) * _ = _
      rw [deltaHalf_two] <;> rfl
    have e4 : deltaHalf k m g = midChar k ψ₁ (midProj k h ψ₁ q) *
        deltaHalf k (fun i => m (toLex (Sum.inl i))) (fun i => g (toLex (.inl i))) := by
      rw [e3, e2, det_leviEmb, e1, deltaHalf_lex, ← Fintype.card_congr ψ₀, ← Fintype.card_congr ψ₁]
      ac_rfl
    have hc := TensorProduct.map_comm (ρ₀ fun i => g (toLex (.inl i))) (ρ₁ fun j => g (toLex (.inr j))) x
    show (deltaHalf k m g : ℂ) • σ g (κ (TensorProduct.comm ℂ W V x)) = (midChar k ψ₁ (midProj k h ψ₁ q) : ℂ) •
      κ (TensorProduct.comm ℂ W V (TensorProduct.map (ρ₁ (midProj k h ψ₁ q).1)
        ((deltaHalf k _ (leviProj k ψ₀ ⟨_, h2⟩) : ℂ) • ρ₀ (leviProj k ψ₀ ⟨_, h2⟩)) x))
    rw [hκ, e4, e0, e1, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, map_smul, smul_smul,
      Units.val_mul, hc]
end GlobalTheory.SmGL.StagesTwo
