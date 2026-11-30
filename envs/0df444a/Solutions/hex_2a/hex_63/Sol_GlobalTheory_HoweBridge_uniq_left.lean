-- Prove2me | solution 1 for GlobalTheory.HoweBridge.uniq_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:16.037128+00:00
-- url     : https://prove2.me/submissions/821f3d8b-4734-49eb-98b6-0187b02125e7

import Mathlib
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_1b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverseStatement
import Definitions.hex_3e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTwistDetStatement
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTrivialRankZeroStatement
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HoweDualityOfMinguez
import Theorems.hex_8e.hex_8d.Thm_GlobalTheory_HoweBridge_exists_form_ne_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_81.hex_db.Thm_GlobalTheory_T_om_quotient_trivial_rank_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.HoweBridge
theorem _root_.solution (hM : GlobalTheory.Published.MinguezThetaGL) (r n : ℕ) {V V' W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ (GL (Fin r) k) V) (σ' : Representation ℂ (GL (Fin r) k) V')
    (τ : Representation ℂ (GL (Fin n) k) W) (hσ : IsSmooth σ) (hσi : σ.IsIrreducible)
    (hσ' : IsSmooth σ') (hσ'i : σ'.IsIrreducible) (hτ : IsSmooth τ) (hτi : τ.IsIrreducible)
    (h1 : OmQuot 1 σ τ) (h2 : OmQuot 1 σ' τ) : Nonempty (σ.Equiv σ') := by
  by_cases h0 : r = 0 ∨ n = 0
  · obtain ⟨⟨a⟩, -⟩ := GlobalTheory.T.om_quotient_trivial_rank_zero k r n V W σ τ h0 hσi hτi h1
    obtain ⟨⟨b⟩, -⟩ := GlobalTheory.T.om_quotient_trivial_rank_zero k r n V' W σ' τ h0 hσ'i hτi h2
    exact ⟨a.trans b.symm⟩
  · push_neg at h0
    obtain ⟨F, hF0, hF⟩ := h1
    obtain ⟨Φ₀, hΦ₀⟩ : ∃ Φ, F Φ ≠ 0 := by
      by_contra h
      push_neg at h
      exact hF0 (LinearMap.ext h)
    obtain ⟨ℓ, hℓ⟩ := exists_form_ne_zero hΦ₀
    let f : SB (Matrix (Fin n) (Fin r) k) →ₗ[ℂ] W :=
      (TensorProduct.lid ℂ W).toLinearMap ∘ₗ TensorProduct.map ℓ LinearMap.id ∘ₗ F
    have hf0 : f ≠ 0 := fun h => hℓ (LinearMap.congr_fun h Φ₀)
    have hf : ∀ (h : GL (Fin n) k) (Φ Φ' : SB (Matrix (Fin n) (Fin r) k)),
        (Φ' : Matrix (Fin n) (Fin r) k → ℂ) = om 1 (1 : GL (Fin r) k) h Φ → f Φ' = τ h (f Φ) := by
      intro h Φ Φ' hΦ
      have e1 := hF 1 h Φ Φ' hΦ
      simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, e1, map_one]
      generalize F Φ = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul v w => simp
      | add y z hy hz => simp only [map_add, hy, hz]
    obtain ⟨V0, _, _, π', -, -, -, hU, -⟩ :=
      hM k n r (Nat.one_le_iff_ne_zero.2 h0.2) (Nat.one_le_iff_ne_zero.2 h0.1) W τ hτ hτi ⟨f, hf0, hf⟩
    obtain ⟨a⟩ := hU V σ hσ hσi ⟨F, hF0, hF⟩
    obtain ⟨b⟩ := hU V' σ' hσ' hσ'i h2
    exact ⟨a.trans b.symm⟩
end GlobalTheory.HoweBridge
