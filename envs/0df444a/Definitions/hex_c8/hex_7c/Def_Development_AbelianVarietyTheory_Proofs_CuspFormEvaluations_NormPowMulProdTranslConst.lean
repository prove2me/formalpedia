-- Prove2me | Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormPowMulProdTranslConst
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormPowMulProdTranslConst
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T07:44:23.668167+00:00
-- url     : https://prove2.me/theorems/c87c4186-b499-5bf0-8ea6-07223bd6a0e1
-- title:
--   Norm Pow Mul Prod Transl Const
-- statement:
--   Definitions and structural lemmas for Norm Pow Mul Prod Transl Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/NormPowMulProdTranslConst.lean

import Mathlib
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_dc.Thm_GlobalTheory_ThFr_mix_self
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ThFr.mix_self
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero


set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
namespace GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {g : ℕ}
  (idx : Fin g ≃ X.Ψ × Fin r)
section Coord
variable (bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
def ratPt : (Fin g ⊕ Fin g → ℚ) →ₗ[ℚ] (Fin r → E) :=
  Fintype.linearCombination ℚ fun s => (bas (Pi.single s 1) : Fin r → E)
theorem coe_bas_eq_sum (m : Fin g ⊕ Fin g → ℤ) :
    (bas m : Fin r → E) = ∑ s, m s • (bas (Pi.single s 1) : Fin r → E) := by
  have hm : m = ∑ s, m s • (Pi.single s 1 : Fin g ⊕ Fin g → ℤ) := by
    ext t; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hm]
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul]
  push_cast
  rfl
theorem ratPt_bijective : Function.Bijective (ratPt bas) := by
  set v : Fin g ⊕ Fin g → (Fin r → E) := fun s => (bas (Pi.single s 1) : Fin r → E) with hv
  have hΛ : ∀ l ∈ X.Λ, l ∈ Submodule.span ℚ (Set.range v) := by
    intro l hl
    have h := coe_bas_eq_sum bas (bas.symm ⟨l, hl⟩)
    rw [LinearEquiv.apply_symm_apply] at h
    have key : ((⟨l, hl⟩ : X.Λ) : Fin r → E) ∈ Submodule.span ℚ (Set.range v) := by
      rw [h]
      exact Submodule.sum_mem _ fun s _ => zsmul_mem (Submodule.subset_span (Set.mem_range_self s)) _
    exact key
  refine ⟨?_, ?_⟩
  · have h1 : LinearIndependent ℤ v := by
      have hb := ((Pi.basisFun ℤ (Fin g ⊕ Fin g)).map bas).linearIndependent
      have h2 := hb.map' (X.Λ.subtype.restrictScalars ℤ)
        (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
      have hfun : v = ⇑(X.Λ.subtype.restrictScalars ℤ) ∘
          ⇑((Pi.basisFun ℤ (Fin g ⊕ Fin g)).map bas) := by
        ext s; simp [v]
      rw [hfun]
      exact h2
    have h3 : LinearIndependent ℚ v := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h1
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp h3
  · rw [← LinearMap.range_eq_top]
    show LinearMap.range (Fintype.linearCombination ℚ v) = ⊤
    rw [Fintype.range_linearCombination]
    have hsmul : ∀ (e : E) (w : Fin r → E), w ∈ Submodule.span ℚ (Set.range v) →
        e • w ∈ Submodule.span ℚ (Set.range v) := by
      intro e w hw
      obtain ⟨d, o, hd, hdo⟩ :=
        (IsFractionRing.isAlgebraic_iff ℤ ℚ E |>.mpr (.of_finite ℚ e)).exists_nsmul_eq (𝓞 E)
      induction hw using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        have h1 : o • v s ∈ X.Λ := X.Λ.smul_mem o (bas (Pi.single s 1)).2
        have h2 : (o • v s : Fin r → E) = ((d : ℚ) • e) • v s := by
          rw [Nat.cast_smul_eq_nsmul ℚ, hdo, algebraMap_smul]
        have h3 : e • v s = ((d : ℚ)⁻¹) • (o • v s) := by
          rw [h2, smul_assoc, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hd), one_smul]
        rw [h3]
        exact Submodule.smul_mem _ _ (hΛ _ h1)
      | zero => simp
      | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
      | smul q y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ q hy
    let S : Submodule E (Fin r → E) :=
      { toAddSubmonoid := (Submodule.span ℚ (Set.range v)).toAddSubmonoid
        smul_mem' := fun e w hw => hsmul e w hw }
    have hS : S = ⊤ := by
      rw [eq_top_iff, ← X.Λ_span, Submodule.span_le]
      intro l hl
      exact hΛ l hl
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ S := hS ▸ Submodule.mem_top
    exact hw
def ratCoord : (Fin r → E) ≃ₗ[ℚ] (Fin g ⊕ Fin g → ℚ) :=
  (LinearEquiv.ofBijective (ratPt bas) (ratPt_bijective bas)).symm
def realCoord (y : Fin r → E) : Fin g ⊕ Fin g → ℝ := fun s => (ratCoord bas y s : ℝ)
def thPt {q0 : ℕ} (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ)
    (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ) (a₀ b₀ : Fin g → ℝ) (y : Fin n → Fin r → E)
    (P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) : Frame X.Ψ r → ℂ :=
  thFr X hr bas idx n (fun k => a₀ + realCoord bas (y k) ∘ Sum.inr)
    (fun k => b₀ + realCoord bas (y k) ∘ Sum.inl) P
end Coord
section Series
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {q0 : ℕ} (hr : X.p0 + q0 = r) {n : ℕ}
variable (hs : IsSympl X bas) (hs' : IsSympl X bas') (hn : Even n)
include hs hs' hn
end Series
end
end GlobalTheory.ThFr


