-- Prove2me | solution 1 for GlobalTheory.SW.DblZero.exists_eq_mul_ip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:27:12.134513+00:00
-- url     : https://prove2.me/submissions/bf6f85bf-86e0-44d9-b147-2ef0ee9be2aa

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ea.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FinsumQuotientOfLe
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_a6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TestFunctionWitness
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_42.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLawsStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNorm
import Theorems.hex_85.hex_f5.Thm_GlobalTheory_SW_DblZero_ip_self_ne_zero
import Theorems.hex_de.hex_8d.Thm_GlobalTheory_SW_DblZero_heisS_cosetInd_zero
import Theorems.hex_c9.hex_8c.Thm_GlobalTheory_SW_DblZero_isSB_cosetInd
import Theorems.hex_73.hex_1b.Thm_GlobalTheory_SW_DblZero_heisS_cosetInd_char
import Theorems.hex_2e.hex_e1.Thm_GlobalTheory_SW_DblZero_eq_sum_cosetInd
import Theorems.hex_24.hex_fd.Thm_GlobalTheory_SW_DblZero_map_sum_of_isSB
import Theorems.hex_3b.hex_6d.Thm_GlobalTheory_SW_HaarAlg_hasLevel_mul
import Theorems.hex_7b.hex_f2.Thm_GlobalTheory_SW_IpPos_hasLevel_mul
import Theorems.hex_6f.hex_16.Thm_GlobalTheory_SW_IpPos_ip_eq_sum
import Theorems.hex_7c.hex_9d.Thm_GlobalTheory_SW_ThetaProd_hasLevel_mul
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_fd.hex_9f.Thm_GlobalTheory_SW_ind_isSB
import Theorems.hex_8f.hex_e1.Thm_GlobalTheory_SW_ind_ne_zero
import Theorems.hex_d1.hex_da.Thm_GlobalTheory_SW_ind_sb
import Theorems.hex_a1.hex_11.Thm_GlobalTheory_SW_isSB_zero
import Theorems.hex_66.hex_28.Thm_GlobalTheory_T_rationalSchwartzBruhat_algebra_integral_linear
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblZero
variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.SW.DblZero
theorem _root_.solution (l : (Matrix κ ι ℚ → ℂ) → (Matrix κ ι ℚ → ℂ) → ℂ)
    (h1 : ∀ φ φ' ψ, IsSB φ → IsSB φ' → IsSB ψ → l (φ + φ') ψ = l φ ψ + l φ' ψ)
    (h2 : ∀ φ ψ ψ', IsSB φ → IsSB ψ → IsSB ψ' → l φ (ψ + ψ') = l φ ψ + l φ ψ')
    (hs : ∀ (a b : ℂ) φ ψ, IsSB φ → IsSB ψ → l (a • φ) (b • ψ) = a * conj b * l φ ψ)
    (hi : ∀ a b φ ψ, IsSB φ → IsSB ψ → l (heisS a b φ) (heisS a b ψ) = l φ ψ) :
    ∃ c : ℂ, ∀ φ ψ, IsSB φ → IsSB ψ → l φ ψ = c * ip φ ψ := by
  have sm : ∀ (c : ℂ) (φ : Matrix κ ι ℚ → ℂ), IsSB φ → IsSB (c • φ) := fun c φ h =>
    (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ h h).2.1 c
  have lev : ∀ R : ℕ, 0 < R → ∃ c : ℂ, ∀ φ ψ, HasLevel R φ → HasLevel R ψ →
      l φ ψ = c * ip φ ψ := by
    intro R hR
    have hRQ : (R : ℚ) ≠ 0 := by exact_mod_cast hR.ne'
    have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have sb := isSB_cosetInd (κ := κ) (ι := ι) hR
    have diag : ∀ q, l (cosetInd R q) (cosetInd R q) = l (cosetInd R 0) (cosetInd R 0) := by
      intro q
      rw [← heisS_cosetInd_zero, hi _ _ _ _ (sb 0) (sb 0)]
    have off : ∀ q q', q ≠ q' → l (cosetInd R q) (cosetInd R q') = 0 := by
      intro q q' hne
      by_contra h0
      apply hne
      have key : ∀ k i, IsIntegral ℤ ((R : ℚ)⁻¹ * (-q'.out + q.out) k i) := by
        intro k i
        have := hi (Matrix.single k i (R : ℚ)⁻¹) 0 _ _ (sb q) (sb q')
        rw [heisS_cosetInd_char hR, heisS_cosetInd_char hR, hs _ _ _ _ (sb q) (sb q'),
          mul_eq_right₀ h0, ← Complex.exp_conj, ← Complex.exp_add, Complex.exp_eq_one_iff] at this
        obtain ⟨m, hm⟩ := this
        simp only [map_mul, map_ofNat, conj_ofReal, conj_I, map_ratCast] at hm
        have e : (((R : ℚ)⁻¹ * (-q'.out + q.out) k i : ℚ) : ℂ) = ((m : ℚ) : ℂ) := by
          apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
          simp only [Matrix.add_apply, Matrix.neg_apply]
          push_cast at hm ⊢
          linear_combination hm
        rw [Rat.cast_injective e]
        exact isIntegral_algebraMap (R := ℤ) (x := m)
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      symm
      apply QuotientAddGroup.eq.2
      refine AddSubgroup.subset_closure ⟨(R : ℚ)⁻¹ • (-q'.out + q.out), key, ?_⟩
      rw [smul_inv_smul₀ hRQ]
    refine ⟨l (cosetInd R 0) (cosetInd R 0) *
      (R : ℂ) ^ (Module.finrank ℚ ℚ * (Fintype.card κ * Fintype.card ι)), fun φ ψ hφ hψ => ?_⟩
    have z1 : ∀ ψ, IsSB ψ → l 0 ψ = 0 := fun ψ h => by
      simpa using hs 0 1 0 ψ isSB_zero h
    have z2 : ∀ ψ, IsSB ψ → l ψ 0 = 0 := fun ψ h => by
      simpa using hs 1 0 ψ 0 h isSB_zero
    rw [IpPos.ip_eq_sum hR hφ hψ, mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ hRC),
      Finset.mul_sum]
    conv_lhs => rw [eq_sum_cosetInd hR hφ]
    rw [(map_sum_of_isSB (fun φ => l φ ψ) (z1 _ ⟨R, hR, hψ⟩)
      (fun _ _ a b => h1 _ _ _ a b ⟨R, hR, hψ⟩) _ (fun q => sm _ _ (sb q)) _).2]
    refine Finset.sum_congr rfl fun q hq => ?_
    conv_lhs => rw [eq_sum_cosetInd hR hψ]
    rw [(map_sum_of_isSB (l _) (z2 _ (sm _ _ (sb q)))
      (fun _ _ a b => h2 _ _ _ (sm _ _ (sb q)) a b) _ (fun q => sm _ _ (sb q)) _).2,
      Finset.sum_eq_single_of_mem q hq, hs _ _ _ _ (sb q) (sb q), diag, mul_comm]
    intro q' _ hne
    rw [hs _ _ _ _ (sb q) (sb q'), off _ _ hne.symm, mul_zero]
  obtain ⟨c, hc⟩ := lev 1 one_pos
  refine ⟨c, ?_⟩
  rintro φ ψ ⟨R, hR, hφ⟩ ⟨S, hS, hψ⟩
  obtain ⟨c', hc'⟩ := lev (R * S) (Nat.mul_pos hR hS)
  have hl : HasLevel (R * S) (fun x : Matrix κ ι ℚ => if IntM x then (1 : ℂ) else 0) := by
    simpa using IpPos.hasLevel_mul (ind_sb (K := ℚ) (κ := κ) (ι := ι)) (R * S)
  have e := (hc' _ _ hl hl).symm.trans (hc _ _ ind_sb ind_sb)
  rw [mul_left_inj' (ip_self_ne_zero ind_isSB ind_ne_zero)] at e
  rw [← e]
  exact hc' _ _ (IpPos.hasLevel_mul hφ S) (mul_comm S R ▸ IpPos.hasLevel_mul hψ R)
end GlobalTheory.SW.DblZero
