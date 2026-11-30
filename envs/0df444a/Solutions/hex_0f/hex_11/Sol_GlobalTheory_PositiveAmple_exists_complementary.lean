-- Prove2me | solution 1 for GlobalTheory.PositiveAmple.exists_complementary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:31:25.6845+00:00
-- url     : https://prove2.me/submissions/8bd96e7d-cb35-4c29-98a8-313d08771e5f

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EvalDivOfIsHomogeneous
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsThetaSeriesApplyNeZeroOfLargeForm
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfLifting
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HermFormSwapOfIsHermitian
import Definitions.hex_28.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfComplementary
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfHermFormPos
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_9d.hex_20.Thm_GlobalTheory_LatticeHom_continuous_re_hermForm
import Theorems.hex_c5.hex_1b.Thm_GlobalTheory_LatticeHom_exists_hermForm_pull
import Theorems.hex_92.hex_60.Thm_GlobalTheory_LatticeHom_exists_le_mul_of_homogeneous
import Theorems.hex_53.hex_20.Thm_GlobalTheory_LatticeHom_re_hermForm_real_smul
import Theorems.hex_fc.hex_f8.Thm_GlobalTheory_LatticeHom_semicharacter_add
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_2a.hex_ca.Thm_GlobalTheory_ThetaLarge_exists_theta_apply_ne_zero
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PositiveAmple
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ}
open Complex Matrix LatticeHom
namespace GlobalTheory.PositiveAmple
theorem _root_.solution (u : HolUnif A L g) (hL : L.IsLB) {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
    (h : u.IsAH Hm χ) (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (hF : ∀ l ∈ u.Λ, F l ∈ u.Λ) (κ : ℕ)
    (hpos : ∀ z, z ≠ 0 → (hermForm Hm (F z) (F z)).re < κ * (hermForm Hm z z).re) (a : ℕ) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ z₀, ∃ G : (Fin g → ℂ) → ℂ, G z₀ ≠ 0 ∧ ∀ θ θ₁, u.IsThetaFn Hm χ N θ →
      u.IsThetaFn Hm χ a θ₁ → u.IsThetaFn Hm χ (κ * N) (fun z => θ (F z) * (θ₁ z * G z)) := by
  obtain ⟨K, hK, hKF⟩ := exists_hermForm_pull h.1 F
  have hform : ∀ (c d : ℂ) z w, hermForm (c • Hm - d • K) z w =
      c * hermForm Hm z w - d * hermForm Hm (F z) (F w) := fun c d z w => by
    rw [← hKF]
    simp only [hermForm, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hre : ∀ z, (hermForm ((κ : ℂ) • Hm - (1 : ℂ) • K) z z).re =
      κ * (hermForm Hm z z).re - (hermForm Hm (F z) (F z)).re := fun z => by
    rw [hform]
    simp only [sub_re, mul_re, natCast_re, natCast_im, zero_mul, sub_zero, _root_.one_mul]
  have hp : ∀ z, z ≠ 0 → 0 < (hermForm ((κ : ℂ) • Hm - (1 : ℂ) • K) z z).re := fun z hz => by
    rw [hre]
    exact sub_pos.2 (hpos z hz)
  obtain ⟨ρ, hρ⟩ := ThetaLarge.exists_theta_apply_ne_zero g u.Λ u.discrete u.full _ hp
  obtain ⟨C, hC⟩ := exists_le_mul_of_homogeneous _ _ (continuous_re_hermForm _) (continuous_re_hermForm Hm) hp
    (re_hermForm_real_smul _) (re_hermForm_real_smul Hm)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (ρ + a * C)
  let φ : u.Λ → u.Λ := fun l => ⟨F l, hF l l.2⟩
  have hφ : ∀ l m, φ (l + m) = φ l + φ m := fun l m => Subtype.ext (map_add F _ _)
  have hχ : ∀ l, χ l ≠ 0 := fun l h0 => by simpa [h0] using h.2.2.1 l
  refine ⟨N₀, fun N hN z₀ => ?_⟩
  have hform' : ∀ z w, z ⬝ᵥ (((κ * N : ℕ) - a : ℂ) • Hm - (N : ℂ) • K).mulVec (star w) =
      ((κ * N : ℕ) - a : ℂ) * hermForm Hm z w - N * hermForm Hm (F z) (F w) := hform _ _
  refine (hρ (((κ * N : ℕ) - a : ℂ) • Hm - (N : ℂ) • K) (fun l => χ l ^ (κ * N) / (χ l ^ a * χ (φ l) ^ N))
    ((h.1.smul ((IsSelfAdjoint.natCast _).sub (IsSelfAdjoint.natCast _))).sub (hK.smul (IsSelfAdjoint.natCast N)))
    (fun z => ?_) (fun l => ?_) (fun l m => ?_) z₀).elim ?_
  rotate_right
  · rintro G ⟨hGd, hG0, hG⟩
    refine ⟨G, hG0, fun θ θ₁ hθ hθ₁ => ⟨?_, fun l z => ?_⟩⟩
    · exact (hθ.1.comp F.toContinuousLinearMap.differentiable).mul (hθ₁.1.mul hGd)
    · have h1 := hθ.2 (φ l) (F z)
      have h2 := hχ (φ l)
      have h3 := hχ l
      have he : cexp (Real.pi * hermForm Hm (F z) (F l) + Real.pi / 2 * hermForm Hm (F l) (F l)) ^ N *
          cexp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) ^ a *
          cexp (Real.pi * (((κ * N : ℕ) - a : ℂ) * hermForm Hm z l - N * hermForm Hm (F z) (F l)) +
            Real.pi / 2 * (((κ * N : ℕ) - a : ℂ) * hermForm Hm l l - N * hermForm Hm (F l) (F l))) =
          cexp (Real.pi * hermForm Hm z l + Real.pi / 2 * hermForm Hm l l) ^ (κ * N) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      change θ (F z + F l) = (_ * cexp (Real.pi * hermForm Hm (F z) (F l) +
        Real.pi / 2 * hermForm Hm (F l) (F l))) ^ N * _ at h1
      change θ (F (z + l)) * (θ₁ (z + l) * G (z + l)) = _ * (θ (F z) * (θ₁ z * G z))
      rw [map_add, h1, hθ₁.2, hG, hform', hform', mul_pow, mul_pow, mul_pow, ← he]
      field_simp
  · rw [hform']
    change ρ * (hermForm _ z z).re ≤ _
    have h0 : 0 ≤ (hermForm ((κ : ℂ) • Hm - (1 : ℂ) • K) z z).re := by
      by_cases hz : z = 0
      · simp [hz, hermForm]
      · exact (hp z hz).le
    have h1 := mul_le_mul_of_nonneg_left (hC z) (Nat.cast_nonneg (α := ℝ) a)
    have h2 := mul_le_mul_of_nonneg_right (hN₀.trans (Nat.cast_le.2 hN)) h0
    simp only [sub_re, mul_re, sub_im, natCast_re, natCast_im, zero_mul, sub_zero]
    rw [hre] at h1 h2 ⊢
    push_cast
    linarith
  · simp only [norm_div, norm_mul, norm_pow, h.2.2.1, one_pow, div_one, _root_.mul_one]
  · have h2 := hχ (φ l)
    have h3 := hχ (φ m)
    have h4 := hχ l
    have h5 := hχ m
    have he : cexp (Real.pi * I * (hermForm Hm l m).im) ^ (κ * N) =
        cexp (Real.pi * I * (((κ * N : ℕ) - a : ℂ) * hermForm Hm l m - N * hermForm Hm (F l) (F m)).im) *
        cexp (Real.pi * I * (hermForm Hm l m).im) ^ a * cexp (Real.pi * I * (hermForm Hm (φ l) (φ m)).im) ^ N := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [φ, sub_im, sub_re, mul_im, natCast_re, natCast_im, zero_mul, add_zero, sub_zero]
      push_cast
      ring
    have h6 := Complex.exp_ne_zero (Real.pi * I * (hermForm Hm (φ l) (φ m)).im)
    have h7 := Complex.exp_ne_zero (Real.pi * I * (hermForm Hm l m).im)
    rw [hφ, semicharacter_add u hL h, semicharacter_add u hL h, hform']
    simp only [mul_pow]
    rw [he]
    field_simp
end GlobalTheory.PositiveAmple
