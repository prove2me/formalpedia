-- Prove2me | Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisensteinWronskianNeZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T00:53:11.854003+00:00
-- url     : https://prove2.me/theorems/21fee4ff-7ee9-48a8-be7f-ebe0c15745cc
-- title:
--   Eisenstein Wronskian Ne Zero
-- statement:
--   Definitions and structural lemmas for Eisenstein Wronskian Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EisensteinWronskianNeZero.lean

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_ed.hex_34.Def_ReciprocityTheory_DualLattices_HasSumNormalizedDeriv
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_22.hex_c2.Thm_GlobalTheory_OddFrame_IsMF_mul
import Theorems.hex_46.hex_50.Thm_GlobalTheory_OddFrame_IsMF_smul
import Theorems.hex_02.hex_43.Thm_GlobalTheory_OddFrame_IsMF_sub
import Theorems.hex_9c.hex_e7.Thm_ReciprocityTheory_PGsh_hasSum_normalizedDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF


set_option autoImplicit false
open UpperHalfPlane hiding I
open Complex ModularForm ModularFormClass MatrixGroups Function Filter EisensteinSeries
open scoped Real Manifold Topology ModularForm
namespace GlobalTheory.EisWronskian
local notation "𝕢" => Periodic.qParam
local notation "D" => Derivative.normalizedDerivOfComplex
lemma qParam_add_one (z : ℂ) : 𝕢 1 (z + 1) = 𝕢 1 z := by
  simp only [Periodic.qParam, Complex.ofReal_one, div_one, mul_add, mul_one, Complex.exp_add,
    Complex.exp_two_pi_mul_I]
def Good (G : ℍ → ℂ) : Prop :=
  Periodic (G ∘ ofComplex) 1 ∧ MDiff G ∧ IsBoundedAtImInfty G
lemma good_of_hasSum {G : ℍ → ℂ} {c : ℕ → ℂ}
    (hG : ∀ τ : ℍ, HasSum (fun m ↦ c m • 𝕢 1 τ ^ m) (G τ)) (hol : MDiff G) : Good G := by
  refine ⟨?_, hol, isBoundedAtImInfty_of_hasSum_qExpansion one_pos hG⟩
  intro w
  by_cases hw : 0 < im w
  · have h1 : 0 < im (w + 1) := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos h1, ofComplex_apply_of_im_pos hw]
    refine (hG ⟨w + 1, h1⟩).unique ?_
    have := hG ⟨w, hw⟩
    simpa [qParam_add_one] using this
  · have h1 : im (w + 1) ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos h1, ofComplex_apply_of_im_nonpos (not_lt.mp hw)]
lemma Good.mul {G H : ℍ → ℂ} (hG : Good G) (hH : Good H) : Good (G * H) :=
  ⟨hG.1.mul hH.1, hG.2.1.mul hH.2.1, hG.2.2.mul hH.2.2⟩
lemma Good.smul {G : ℍ → ℂ} (hG : Good G) (a : ℂ) : Good (a • G) :=
  ⟨hG.1.smul a, hG.2.1.const_smul a, hG.2.2.smul a⟩
lemma Good.sub {G H : ℍ → ℂ} (hG : Good G) (hH : Good H) : Good (G - H) :=
  ⟨hG.1.sub hH.1, hG.2.1.sub hH.2.1, hG.2.2.sub hH.2.2⟩
lemma hasSum_f {w : ℤ} (f : ModularForm 𝒮ℒ w) (τ : ℍ) :
    HasSum (fun m ↦ (qExpansion 1 f).coeff m • 𝕢 1 τ ^ m) (f τ) := by
  have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
  simpa [smul_eq_mul] using
    UpperHalfPlane.hasSum_qExpansion one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
lemma hasSum_Df {w : ℤ} (f : ModularForm 𝒮ℒ w) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ ((m : ℂ) * (qExpansion 1 f).coeff m) • 𝕢 1 τ ^ m) (D f τ) :=
  ReciprocityTheory.PGsh.hasSum_normalizedDeriv (hasSum_f f) τ
lemma good_f {w : ℤ} (f : ModularForm 𝒮ℒ w) : Good f :=
  good_of_hasSum (hasSum_f f) (ModularFormClass.holo f)
lemma good_Df {w : ℤ} (f : ModularForm 𝒮ℒ w) : Good (D f) :=
  good_of_hasSum (hasSum_Df f)
    (Derivative.normalizedDerivOfComplex_mdifferentiable (ModularFormClass.holo f))
noncomputable def wr : ℍ → ℂ :=
  (2 : ℂ) • (⇑E₄ * D E₆) - (3 : ℂ) • (⇑E₆ * D E₄)
lemma good_wr : Good wr :=
  (((good_f E₄).mul (good_Df E₆)).smul _).sub (((good_f E₆).mul (good_Df E₄)).smul _)
lemma wr_eq : wr = (2 : ℂ) • (⇑E₄ * Derivative.serreDerivative ((6 : ℤ) : ℂ) E₆) -
    (3 : ℂ) • (⇑E₆ * Derivative.serreDerivative ((4 : ℤ) : ℂ) E₄) := by
  ext z
  simp only [wr, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    Derivative.serreDerivative_apply]
  push_cast
  ring
lemma wr_slash (γ : SL(2, ℤ)) : wr ∣[(12 : ℤ)] γ = wr := by
  have h4 : (⇑E₄) ∣[(4 : ℤ)] γ = ⇑E₄ := E₄.slash_action_eq' _ ⟨γ, rfl⟩
  have h6 : (⇑E₆) ∣[(6 : ℤ)] γ = ⇑E₆ := E₆.slash_action_eq' _ ⟨γ, rfl⟩
  have s4 := Derivative.serreDerivative_slash_equivariant (k := 4) (γ := γ)
    (ModularFormClass.holo E₄)
  have s6 := Derivative.serreDerivative_slash_equivariant (k := 6) (γ := γ)
    (ModularFormClass.holo E₆)
  rw [h4] at s4
  rw [h6] at s6
  have m1 := ModularForm.mul_slash_SL2 4 (6 + 2) γ (⇑E₄)
    (Derivative.serreDerivative ((6 : ℤ) : ℂ) E₆)
  have m2 := ModularForm.mul_slash_SL2 6 (4 + 2) γ (⇑E₆)
    (Derivative.serreDerivative ((4 : ℤ) : ℂ) E₄)
  rw [h4, s6, show (4 + (6 + 2) : ℤ) = 12 by norm_num] at m1
  rw [h6, s4, show (6 + (4 + 2) : ℤ) = 12 by norm_num] at m2
  rw [wr_eq, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    ModularForm.SL_smul_slash, ModularForm.SL_smul_slash, m1, m2]
noncomputable def wrForm : ModularForm 𝒮ℒ 12 where
  toFun := wr
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact wr_slash A
  holo' := good_wr.2.1
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [wr_slash γ]
    exact good_wr.2.2
end GlobalTheory.EisWronskian


