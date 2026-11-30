-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ThetaSpan.card_le_of_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:44:05.526645+00:00
-- url     : https://prove2.me/submissions/6876734f-7a54-4214-8ca8-a045b4ed3665

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
import Theorems.hex_33.hex_20.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_add_left
import Theorems.hex_38.hex_6d.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_smul_left
import Theorems.hex_18.hex_99.Thm_GlobalTheory_CompanionTheory_ThetaSpan_hh_smul_right
import Theorems.hex_49.hex_cd.Thm_GlobalTheory_CompanionTheory_ThetaSpan_real_smul_eq
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_ClassicalTheta_card_le_pow_of_linearIndependent
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a0.hex_b9.Thm_GlobalTheory_SiegelNormalForm_exists_normal_form
import Theorems.hex_37.hex_38.Thm_GlobalTheory_card_le_pow_of_linearIndependent_theta_principal
import Theorems.hex_b7.hex_ca.Thm_GlobalTheory_entire_periodic_eq_zero_of_fourierCoeff_eq_zero
import Theorems.hex_51.hex_eb.Thm_GlobalTheory_fourierCoeff_unitCube_translate_of_entire_periodic
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.CompanionTheory.ThetaSpan
theorem _root_.solution (Λ : Submodule ℤ (Fin g → ℂ)) [hd : DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re)
    (χ : Λ → ℂ) (hχ : ∀ l, ‖χ l‖ = 1)
    (hint : ∀ l l' : Λ, ∃ k : ℤ, (hh Hm l l').im = k)
    (huni : ∀ w : Fin g → ℂ, (∀ l : Λ, ∃ k : ℤ, (hh Hm w l).im = k) → w ∈ Λ)
    (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (f : Fin N → (Fin g → ℂ) → ℂ)
    (hf : ∀ k, Differentiable ℂ (f k) ∧ ∀ (l : Λ) z, f k (z + l) =
      (χ l * cexp (Real.pi * hh Hm z l + Real.pi / 2 * hh Hm l l)) ^ n * f k z)
    (hli : LinearIndependent ℂ f) : N ≤ n ^ g := by
  haveI : IsZLattice ℝ Λ := ⟨hs⟩
  choose k hk using hint
  let Ef : LinearMap.BilinForm ℤ Λ := LinearMap.mk₂ ℤ k
    (fun a b c => Int.cast_injective (α := ℝ) (by
      rw [Int.cast_add, ← hk, ← hk, ← hk, Submodule.coe_add, hh_add_left, add_im]))
    (fun t a c => Int.cast_injective (α := ℝ) (by
      rw [smul_eq_mul, Int.cast_mul, ← hk, ← hk, Submodule.coe_smul,
        show (t • (a : Fin g → ℂ)) = (t : ℂ) • (a : Fin g → ℂ) by ext i; simp, hh_smul_left]
      simp))
    (fun c a b => Int.cast_injective (α := ℝ) (by
      rw [Int.cast_add, ← hk, ← hk, ← hk, Submodule.coe_add, hh_add_right, add_im]))
    (fun t c a => Int.cast_injective (α := ℝ) (by
      rw [smul_eq_mul, Int.cast_mul, ← hk, ← hk, Submodule.coe_smul,
        show (t • (a : Fin g → ℂ)) = (t : ℂ) • (a : Fin g → ℂ) by ext i; simp, hh_smul_right]
      simp))
  have hE : ∀ l l' : Λ, (Ef l l' : ℝ) = (hh Hm l l').im := fun l l' => (hk l l').symm
  let Bf : (Fin g → ℂ) →ₗ[ℝ] Module.Dual ℝ (Fin g → ℂ) := LinearMap.mk₂ ℝ
    (fun z w => (hh Hm z w).im)
    (fun a b c => by rw [hh_add_left, add_im])
    (fun t a c => by rw [real_smul_eq, hh_smul_left]; simp)
    (fun c a b => by rw [hh_add_right, add_im])
    (fun t c a => by rw [real_smul_eq, hh_smul_right]; simp)
  have hBf : ∀ z w, Bf z w = (hh Hm z w).im := fun _ _ => rfl
  have hinj : Function.Injective Bf := by
    refine (injective_iff_map_eq_zero Bf).2 fun z hz => ?_
    by_contra hne
    have h1 := hpos z hne
    have h2 : Bf z (I • z) = 0 := by rw [hz]; rfl
    rw [hBf, hh_smul_right] at h2
    simp only [star_def, conj_I, neg_mul, neg_im, mul_im, I_re, I_im, zero_mul, one_mul,
      zero_add, neg_eq_zero] at h2
    exact h1.ne' h2
  have hsurj : Function.Surjective Bf :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := Fin g → ℂ)).symm).1 hinj
  have hbij : Function.Bijective Ef := by
    refine ⟨(injective_iff_map_eq_zero Ef).2 fun l hl => ?_, fun φ => ?_⟩
    · apply Subtype.ext
      apply hinj
      rw [ZeroMemClass.coe_zero, map_zero]
      have hall : ∀ l' : Λ, Bf l l' = 0 := fun l' => by
        rw [hBf, ← hE, hl]
        simp
      let b0 := Module.Free.chooseBasis ℤ Λ
      let b := b0.ofZLatticeBasis ℝ Λ
      refine b.ext fun i => ?_
      rw [show b i = (b0 i : Fin g → ℂ) from Module.Basis.ofZLatticeBasis_apply ℝ Λ b0 i]
      exact hall _
    · let b0 := Module.Free.chooseBasis ℤ Λ
      let b := b0.ofZLatticeBasis ℝ Λ
      let Φ : Module.Dual ℝ (Fin g → ℂ) := b.constr ℝ fun i => ((φ (b0 i) : ℤ) : ℝ)
      have hΦ : ∀ l : Λ, Φ l = (φ l : ℝ) := by
        have : ((Φ.restrictScalars ℤ) ∘ₗ Λ.subtype) = (Algebra.linearMap ℤ ℝ) ∘ₗ φ := by
          refine b0.ext fun i => ?_
          have e : (b0 i : Fin g → ℂ) = b i := (Module.Basis.ofZLatticeBasis_apply ℝ Λ b0 i).symm
          simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.restrictScalars_apply,
            Algebra.linearMap_apply, e]
          simpa [Φ] using b.constr_basis ℝ (fun i => ((φ (b0 i) : ℤ) : ℝ)) i
        intro l
        simpa using LinearMap.congr_fun this l
      obtain ⟨w, hw⟩ := hsurj Φ
      have hwl : ∀ l : Λ, (hh Hm w l).im = (φ l : ℝ) := fun l => by
        rw [← hBf, hw, hΦ]
      refine ⟨⟨w, huni w fun l => ⟨_, hwl l⟩⟩, LinearMap.ext fun l => ?_⟩
      refine Int.cast_injective (α := ℝ) ?_
      rw [hE]
      exact hwl l
  exact GlobalTheory.card_le_pow_of_linearIndependent_theta_principal
    GlobalTheory.SiegelNormalForm.exists_normal_form
    (GlobalTheory.ClassicalTheta.card_le_pow_of_linearIndependent
      GlobalTheory.fourierCoeff_unitCube_translate_of_entire_periodic
      (GlobalTheory.entire_periodic_eq_zero_of_fourierCoeff_eq_zero
        GlobalTheory.fourierCoeff_unitCube_translate_of_entire_periodic))
    g Λ hd hs Hm χ Ef hH hpos hχ hE hbij n hn N f hf hli
end GlobalTheory.CompanionTheory.ThetaSpan
