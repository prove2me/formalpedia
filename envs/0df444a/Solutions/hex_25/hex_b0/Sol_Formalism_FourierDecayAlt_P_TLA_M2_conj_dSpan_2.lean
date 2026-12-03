-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.TLA.M2.conj_dSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:00:17.977803+00:00
-- url     : https://prove2.me/submissions/8099571c-f4eb-49b8-b370-f30c35f8f11d

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_4b.hex_56.Thm_Formalism_FourierDecayAlt_P_TLA_M2_dSpan_le
import Theorems.hex_34.hex_ba.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g1
import Theorems.hex_94.hex_99.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g2
import Theorems.hex_45.hex_38.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {st : Start A} {X φ τ W Wi s : SlopeTestRemainingChoices S A} (hWW : Wi * W = 1)
    (hk : ∀ M, kMat st M → Commute W M ∧ Commute Wi M ∧ Commute s M)
    (hφ : Commute Wi φ) (hτ : Commute Wi τ)
    (hX : Wi * X * W = X - s) {M : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) : Wi * M * W ∈ dSpan st X φ τ := by
  refine dSpan_le (T := dSpan st X φ τ) (fun M => Wi * M * W) (fun a b => by simp only [mul_add, add_mul])
    (fun z a => ⟨z, by simp only [mul_smul_comm, smul_mul_assoc]⟩) ?_ ?_ ?_ hM
  · intro α β γ hα hβ hγ
    show Wi * (α * (X * β - β * X) * γ) * W ∈ _
    obtain ⟨-, hWiα, -⟩ := hk α hα
    obtain ⟨hWβ, hWiβ, hsβ⟩ := hk β hβ
    obtain ⟨hWγ, -, -⟩ := hk γ hγ
    have hγW : γ * W = W * γ := hWγ.symm.eq
    have e1 : Wi * (X * β) * W = Wi * X * W * β := by
      rw [← mul_assoc Wi X β, mul_assoc (Wi * X) β W, hWβ.symm.eq, ← mul_assoc]
    have e2 : Wi * (β * X) * W = β * (Wi * X * W) := by
      rw [← mul_assoc Wi β X, hWiβ.eq, mul_assoc β Wi X, mul_assoc β (Wi * X) W]
    have hD : Wi * (X * β - β * X) * W = X * β - β * X := by
      rw [mul_sub, sub_mul, e1, e2, hX, sub_mul, mul_sub, hsβ.eq]; abel
    have e : Wi * (α * (X * β - β * X) * γ) * W = α * (X * β - β * X) * γ := by
      calc Wi * (α * (X * β - β * X) * γ) * W = Wi * α * (X * β - β * X) * (γ * W) := by
            simp only [mul_assoc]
        _ = α * Wi * (X * β - β * X) * (W * γ) := by rw [hWiα.eq, hγW]
        _ = α * (Wi * (X * β - β * X) * W) * γ := by simp only [mul_assoc]
        _ = α * (X * β - β * X) * γ := by rw [hD]
    rw [e]
    exact g1 hα hβ hγ
  · intro γ hγ
    show Wi * (φ * γ) * W ∈ _
    obtain ⟨hWγ, -, -⟩ := hk γ hγ
    have hγW : γ * W = W * γ := hWγ.symm.eq
    have e : Wi * (φ * γ) * W = φ * γ := by
      calc Wi * (φ * γ) * W = Wi * φ * (γ * W) := by simp only [mul_assoc]
        _ = φ * Wi * (W * γ) := by rw [hφ.eq, hγW]
        _ = φ * (Wi * W) * γ := by simp only [mul_assoc]
        _ = φ * γ := by rw [hWW, mul_one]
    rw [e]
    exact g2 hγ
  · intro γ hγ
    show Wi * (φ * τ * γ) * W ∈ _
    obtain ⟨hWγ, -, -⟩ := hk γ hγ
    have hγW : γ * W = W * γ := hWγ.symm.eq
    have e : Wi * (φ * τ * γ) * W = φ * τ * γ := by
      calc Wi * (φ * τ * γ) * W = Wi * φ * τ * (γ * W) := by simp only [mul_assoc]
        _ = φ * Wi * τ * (W * γ) := by rw [hφ.eq, hγW]
        _ = φ * (Wi * τ) * (W * γ) := by simp only [mul_assoc]
        _ = φ * (τ * Wi) * (W * γ) := by rw [hτ.eq]
        _ = φ * τ * (Wi * W) * γ := by simp only [mul_assoc]
        _ = φ * τ * γ := by rw [hWW, mul_one]
    rw [e]
    exact g3 hγ
end Formalism.FourierDecayAlt.P.TLA.M2
