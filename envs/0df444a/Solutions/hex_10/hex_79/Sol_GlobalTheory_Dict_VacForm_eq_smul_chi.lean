-- Prove2me | solution 1 for GlobalTheory.Dict.VacForm.eq_smul_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:29:15.952165+00:00
-- url     : https://prove2.me/submissions/1c8e2c5f-20ab-4d8b-a72c-c5c762aaeeb7

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_17.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocycl
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_5a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergOperatorRationalPointLaws
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_f9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodCoordinateThetaOfSignedHeisenbergVacuum
import Theorems.hex_96.hex_d2.Thm_GlobalTheory_Dict_VacForm_sum_single_dot
import Theorems.hex_cc.hex_a9.Thm_GlobalTheory_SW_CharLink_isIntegral_iff_int
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex GlobalTheory GlobalTheory.SW
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.VacForm
variable {n g : ℕ}
namespace GlobalTheory.Dict.VacForm
theorem _root_.solution (ψ : TF n g) (c₁ c₂ : Fin g → ℚ) (hc : ∀ i, c₁ i = 0 ∨ c₁ i = 1 / 2)
    (h1 : ∀ k i, cexp (2 * π * I * c₁ i) • heisS (Matrix.single k i 1) 0 ψ = ψ)
    (h2 : ∀ k i, cexp (2 * π * I * c₂ i) • heisS 0 (Matrix.single k i 1) ψ = ψ) :
    ∃ C : ℂ, ψ = C • CharLink.chi (fun _ => c₁) (fun _ => c₂) := by
  have z0 : ∀ l, (0 : Matrix (Fin n) (Fin g) ℚ) l = 0 := fun _ => rfl
  have base : ∀ (y : Matrix (Fin n) (Fin g) ℚ) (k : Fin n) (i : Fin g),
      ψ (y + Matrix.single k i 1) = cexp (2 * π * I * c₂ i) * ψ y := by
    intro y k i
    have e := congrFun (h2 k i) (y + Matrix.single k i 1)
    simp only [Pi.smul_apply, smul_eq_mul, heisS, add_sub_cancel_right, z0, dotProduct_zero,
      zero_dotProduct, mul_zero, sub_zero, Finset.sum_const_zero, Rat.cast_zero,
      Complex.exp_zero, mul_one] at e
    exact e.symm
  have intg : ∀ x : Matrix (Fin n) (Fin g) ℚ, ψ x ≠ 0 → ∀ k i, IsIntegral ℤ (x k i - c₁ i) := by
    intro x hx k i
    have hsum : (∑ l, (2 * (x l ⬝ᵥ (Matrix.single k i (1 : ℚ)) l) -
        (Matrix.single k i (1 : ℚ)) l ⬝ᵥ (0 : Matrix (Fin n) (Fin g) ℚ) l)) = 2 * x k i := by
      have h0 : ∀ l, (Matrix.single k i (1 : ℚ)) l ⬝ᵥ (0 : Matrix (Fin n) (Fin g) ℚ) l = 0 :=
        fun l => dotProduct_zero _
      simp only [h0, sub_zero]
      rw [← Finset.mul_sum]
      exact congrArg (fun t => 2 * t) (sum_single_dot x k i)
    have e := congrFun (h1 k i) x
    simp only [Pi.smul_apply, smul_eq_mul, heisS, sub_zero] at e
    rw [hsum] at e
    have e2 : cexp (2 * π * I * c₁ i) * cexp (π * I * ((2 * x k i : ℚ) : ℂ)) = 1 := by
      apply mul_right_cancel₀ hx
      linear_combination e
    rw [← Complex.exp_add, Complex.exp_eq_one_iff] at e2
    obtain ⟨m, hm⟩ := e2
    have hq : (c₁ i + x k i : ℚ) = m := by
      have h' : ((c₁ i + x k i : ℚ) : ℂ) = (m : ℂ) := by
        have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
        apply mul_left_cancel₀ h2pi
        push_cast at hm ⊢
        linear_combination hm
      exact_mod_cast h'
    rw [CharLink.isIntegral_iff_int]
    rcases hc i with h0 | h0
    · exact ⟨m, by rw [h0] at hq ⊢; linarith⟩
    · exact ⟨m - 1, by push_cast; rw [h0] at hq ⊢; linarith⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin g) ℚ → ℚ, ∀ y, S y = ∑ l, y l ⬝ᵥ c₂ :=
    ⟨_, fun _ => rfl⟩
  have hSadd : ∀ y k i, S (y + Matrix.single k i 1) = S y + c₂ i := by
    intro y k i
    have h3 : ∀ l, (y + Matrix.single k i (1 : ℚ)) l ⬝ᵥ c₂ =
        y l ⬝ᵥ c₂ + Matrix.single k i (1 : ℚ) l ⬝ᵥ c₂ := fun l => add_dotProduct _ _ _
    rw [hS, hS, Finset.sum_congr rfl fun l _ => h3 l, Finset.sum_add_distrib]
    congr 1
    calc ∑ l, Matrix.single k i (1 : ℚ) l ⬝ᵥ c₂ = ∑ l, c₂ ⬝ᵥ Matrix.single k i (1 : ℚ) l :=
          Finset.sum_congr rfl fun l _ => dotProduct_comm _ _
      _ = c₂ i := sum_single_dot (fun _ => c₂) k i
  obtain ⟨f, hf⟩ : ∃ f : Matrix (Fin n) (Fin g) ℚ → ℂ,
      ∀ y, f y = ψ y * cexp (-(2 * π * I * ((S y : ℚ) : ℂ))) := ⟨_, fun _ => rfl⟩
  have finv : ∀ y k i, f (y + Matrix.single k i 1) = f y := by
    intro y k i
    rw [hf, hf, base, hSadd]
    push_cast
    rw [show -(2 * (π : ℂ) * I * ((S y : ℂ) + (c₂ i : ℂ))) =
      -(2 * π * I * (S y : ℂ)) + -(2 * π * I * (c₂ i : ℂ)) by ring, Complex.exp_add,
      Complex.exp_neg (2 * π * I * (c₂ i : ℂ))]
    field_simp
  have fint : ∀ (m : ℤ) (y : Matrix (Fin n) (Fin g) ℚ) (k : Fin n) (i : Fin g),
      f (y + (m : ℚ) • Matrix.single k i 1) = f y := by
    intro m
    refine Int.induction_on m ?_ ?_ ?_
    · intro y k i; simp
    · intro j ih y k i
      simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
      rw [add_smul, one_smul, ← add_assoc, finv, ih]
    · intro j ih y k i
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
      rw [← finv _ k i, add_assoc, sub_smul, one_smul, sub_add_cancel, ih]
  have fall : ∀ (N : Fin n → Fin g → ℤ) (s : Finset (Fin n × Fin g)) (y : Matrix (Fin n) (Fin g) ℚ),
      f (y + ∑ p ∈ s, ((N p.1 p.2 : ℤ) : ℚ) • Matrix.single p.1 p.2 (1 : ℚ)) = f y := by
    intro N s
    refine Finset.induction_on s ?_ ?_
    · intro y; simp
    · intro a s ha ih y
      rw [Finset.sum_insert ha, ← add_assoc, ih, fint]
  refine ⟨f (Matrix.of fun _ i => c₁ i), ?_⟩
  funext x
  simp only [Pi.smul_apply, smul_eq_mul, CharLink.chi]
  split_ifs with hx
  · choose N hN using fun k i => (CharLink.isIntegral_iff_int _).1 (hx k i)
    have hdec : x = Matrix.of (fun _ i => c₁ i) + ∑ p ∈ (Finset.univ : Finset (Fin n × Fin g)),
        ((N p.1 p.2 : ℤ) : ℚ) • Matrix.single p.1 p.2 (1 : ℚ) := by
      ext k i
      simp [Matrix.sum_apply, Matrix.single_apply, Fintype.sum_prod_type, ite_and, hN]
    have key := fall N Finset.univ (Matrix.of fun _ i => c₁ i)
    rw [← hdec] at key
    rw [← key, hf, hS, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  · rw [mul_zero]
    by_contra hne
    exact hx (intg x hne)
end GlobalTheory.Dict.VacForm
