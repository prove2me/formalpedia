-- Prove2me | solution 1 for GlobalTheory.Hk.UDia.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:23:17.113662+00:00
-- url     : https://prove2.me/submissions/1f5479dd-7cc7-4c0f-976b-1a328db61867

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_c1.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUOperatorExplicitCommDiamondOperatorOfMatrix
import Theorems.hex_3d.hex_59.Thm_GlobalTheory_Hk_UDia_det_gam
import Theorems.hex_78.hex_26.Thm_GlobalTheory_Hk_UDia_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.UDia
namespace GlobalTheory.Hk.UDia
theorem _root_.solution {N l q : ℕ} {k : ℤ} (f : ModularForm (GlobalTheory.Hk.lev N l) k) (ρ : SL(2, ℤ))
    (hcN : ((ρ 1 0 : ℤ) : ZMod (N * l)) = 0) (hq : 0 < q) (j j' : ℕ) (Y : ℤ)
    (hY : ρ 0 1 = ρ 0 0 * j + j * j' * ρ 1 0 - j' * ρ 1 1 - q * Y) (τ : ℍ) :
    (⇑f ∣[k] ρ) (ofComplex (((τ : ℂ) + j) / q)) =
      f (ofComplex ((((ρ • τ : ℍ) : ℂ) + j') / q)) * denom ρ τ ^ (-k) := by
  have hdetZ : ρ 0 0 * ρ 1 1 - ρ 0 1 * ρ 1 0 = 1 := by
    have := ρ.det_coe; rwa [Matrix.det_fin_two] at this
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  set γ : SL(2, ℤ) := ⟨gam (ρ 0 0) (ρ 0 1) (ρ 1 0) (ρ 1 1) j j' q Y,
    det_gam _ _ _ _ _ _ _ _ hdetZ hY⟩ with hγdef
  have hdiv : ((N * l : ℕ) : ℤ) ∣ ρ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcN
  have hN : ((ρ 1 0 : ℤ) : ZMod N) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by push_cast; exact dvd_mul_right _ _) hdiv)
  have hl : ((ρ 1 0 : ℤ) : ZMod l) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_trans (by push_cast; exact dvd_mul_left _ _) hdiv)
  have hγ : γ ∈ GlobalTheory.Hk.lev N l := by
    refine Subgroup.mem_inf.mpr ⟨(Gamma1_mem _ _).mpr ⟨?_, ?_, ?_⟩, Gamma0_mem.mpr ?_⟩
    · have e : γ 0 0 = 1 + ρ 1 0 * (ρ 0 1 - ρ 0 1 * q - ρ 0 0 * j) := by
        simp only [hγdef, gam]; simp; linear_combination hdetZ
      rw [e]; push_cast; rw [hN]; ring
    · have e : γ 1 1 = 1 + ρ 1 0 * (ρ 0 1 + ρ 1 1 * j' + Y) := by
        simp only [hγdef, gam]; simp; linear_combination hdetZ
      rw [e]; push_cast; rw [hN]; ring
    · have e : γ 1 0 = ρ 1 0 * (ρ 1 1 - ρ 1 0 * j - ρ 1 1 * q) := by
        simp only [hγdef, gam]; simp; ring
      rw [e]; push_cast; rw [hN]; ring
    · have e : γ 1 0 = ρ 1 0 * (ρ 1 1 - ρ 1 0 * j - ρ 1 1 * q) := by
        simp only [hγdef, gam]; simp; ring
      rw [e]; push_cast; rw [hl]; ring
  have hpos : ∀ x : ℍ, ∀ n : ℕ, 0 < (((x : ℂ) + n) / q).im := by
    intro x n
    have := x.im_pos
    rw [Complex.div_natCast_im]; simp; positivity
  set w : ℍ := ofComplex (((τ : ℂ) + j) / q) with hwdef
  set z : ℍ := ofComplex ((((ρ • τ : ℍ) : ℂ) + j') / q) with hzdef
  have hwc : (w : ℂ) = ((τ : ℂ) + j) / q := by rw [hwdef, ofComplex_apply_of_im_pos (hpos τ j)]
  have hzc : (z : ℂ) = (((ρ • τ : ℍ) : ℂ) + j') / q := by
    rw [hzdef, ofComplex_apply_of_im_pos (hpos (ρ • τ) j')]
  have hu : ((ρ 1 0 : ℤ) : ℂ) * τ + ((ρ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have := denom_ne_zero ρ τ; rwa [ModularGroup.denom_apply] at this
  have hρτ : ((ρ • τ : ℍ) : ℂ) = (((ρ 0 0 : ℤ) : ℂ) * τ + ((ρ 0 1 : ℤ) : ℂ)) /
      (((ρ 1 0 : ℤ) : ℂ) * τ + ((ρ 1 1 : ℤ) : ℂ)) := by
    rw [coe_specialLinearGroup_apply]; simp
  have hwq : (w : ℂ) * q = τ + j := by rw [hwc]; field_simp
  have hzq : (z : ℂ) * q * (((ρ 1 0 : ℤ) : ℂ) * τ + ((ρ 1 1 : ℤ) : ℂ)) =
      ((ρ 0 0 : ℤ) : ℂ) * τ + ((ρ 0 1 : ℤ) : ℂ) + (j' : ℂ) * (((ρ 1 0 : ℤ) : ℂ) * τ + ((ρ 1 1 : ℤ) : ℂ)) := by
    rw [hzc, div_mul_cancel₀ _ hqC, hρτ, add_mul, div_mul_cancel₀ _ hu]
  have hdetC : ((ρ 0 0 : ℤ) : ℂ) * ((ρ 1 1 : ℤ) : ℂ) - ((ρ 0 1 : ℤ) : ℂ) * ((ρ 1 0 : ℤ) : ℂ) = 1 := by
    exact_mod_cast hdetZ
  have hYC : ((ρ 0 1 : ℤ) : ℂ) = ((ρ 0 0 : ℤ) : ℂ) * (j : ℂ) + (j : ℂ) * (j' : ℂ) * ((ρ 1 0 : ℤ) : ℂ)
      - (j' : ℂ) * ((ρ 1 1 : ℤ) : ℂ) - (q : ℂ) * (Y : ℂ) := by exact_mod_cast hY
  obtain ⟨hA, hB⟩ := alg _ _ _ _ (Y : ℂ) (τ : ℂ) (w : ℂ) (z : ℂ) (j : ℂ) (j' : ℂ) (q : ℂ) hqC hdetC hYC hwq hzq
  have hγ10 : ((γ 1 0 : ℤ) : ℂ) * z + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    have := denom_ne_zero γ z; rwa [ModularGroup.denom_apply] at this
  have hsm : ρ • w = γ • z := by
    apply UpperHalfPlane.ext
    rw [coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
    simp only [hγdef, gam, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    simp only [Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.head_fin_const]
    push_cast
    rw [hA, hB, mul_div_mul_left _ _ hu]
  have hden : denom ρ w = denom ρ τ * denom γ z := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, ModularGroup.denom_apply, hB]
    simp only [hγdef, gam]
    simp
  rw [ModularForm.SL_slash_apply, hsm, SlashInvariantForm.slash_action_eqn_SL'' f hγ z, hden, mul_zpow]
  have h1 := denom_ne_zero ρ τ
  have h2 := denom_ne_zero γ z
  rw [zpow_neg, zpow_neg]
  field_simp
end GlobalTheory.Hk.UDia
