-- Prove2me | solution 1 for GlobalTheory.KeyEq.val_of_isTrl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:48:00.927132+00:00
-- url     : https://prove2.me/submissions/32bcf384-9ad7-421a-b322-db252aa679d5

import Mathlib
import Definitions.hex_1b.hex_02.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_SameObj
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_db.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtScale
import Definitions.hex_7a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfNormalAt
import Definitions.hex_de.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaNormalFormTranslateHalfPeriodStatement
import Definitions.hex_25.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyNormalFormDetRatioTwoTorsionTranslate
import Theorems.hex_85.hex_95.Thm_GlobalTheory_KeyEq_TrVal_isLieComb_comp_cast
import Theorems.hex_1f.hex_e3.Thm_GlobalTheory_KeyEq_TrVal_isLieBasis_cast
import Theorems.hex_ad.hex_c7.Thm_GlobalTheory_KeyEq_TrVal_exists_basis_div
import Theorems.hex_25.hex_7f.Thm_GlobalTheory_KeyEq_TrVal_exists_half
import Theorems.hex_05.hex_ee.Thm_GlobalTheory_KeyEq_TrVal_normalAt_of_param
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e6.hex_54.Thm_GlobalTheory_KeyEq_det_ne_zero_of_normalAt
import Theorems.hex_10.hex_75.Thm_GlobalTheory_KeyEq_normalAt_scale
import Theorems.hex_c1.hex_38.Thm_GlobalTheory_KeyPow_exists_sec_div
import Theorems.hex_cb.hex_1f.Thm_GlobalTheory_KeyPow_normalAt_one_iff
import Theorems.hex_13.hex_ab.Thm_GlobalTheory_PeriodVol_reImCoord_inl
import Theorems.hex_5c.hex_ba.Thm_GlobalTheory_PeriodVol_reImCoord_inr
import Theorems.hex_45.hex_6f.Thm_GlobalTheory_PeriodVol_reImCoord_symm_im
import Theorems.hex_65.hex_28.Thm_GlobalTheory_PeriodVol_reImCoord_symm_re
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_dd.hex_ed.Thm_GlobalTheory_T_thetaNormalForm_translate_halfPeriod
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_14.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_iso
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inl
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_inr
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_im
attribute [local simp] GlobalTheory.PeriodVol.reImCoord_symm_re
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open GlobalTheory.KeyEq
noncomputable section
open GlobalTheory.KeyEq
open TrVal
namespace GlobalTheory.KeyEq
theorem _root_.solution : Out.Laws → ThetaUnifAV → ∀ (x x' : KeyIn ℂ) (p : 𝟙_ (Over (Sp ℂ)) ⟶ x.P.A) (ν : ℂˣ) (t : ℂ), IsTrl x' x p ν → Val x t → Val x' (t * (ν : ℂ) ^ 2) := by
  rintro hL hU x x' p ν t ⟨φ, hg, w, mu, rp, hp, hφ, hw, hmu, hrp, hvv, hth, r₁, r₂, r₃⟩
    ⟨τ, M, a, b, c, hab, hc, hN, rfl⟩
  have hM := det_ne_zero_of_normalAt hU x hN
  haveI := x.P.isAb.comm
  haveI := hφ
  obtain ⟨v₀, hb₀, hv₀, hv₁⟩ := exists_basis_div x.basis M hM
  obtain ⟨th₀, e₀, -, hle⟩ := exists_sec_div x.P.A.hom (mul_inv_cancel₀ hc) x.th
  obtain ⟨th₀', e₀', e₁', hle'⟩ := exists_sec_div x'.P.A.hom (mul_inv_cancel₀ hc) x'.th
  have hth₀ : ∀ s : Sp ℂ, ∃ y : x.P.A.left, x.P.A.hom y = s ∧ y ∈ Out.nonzeroLocus th₀ :=
    fun s => (x.th_ne s).imp fun y hy => ⟨hy.1, hle hy.2⟩
  have hth₀' : ∀ s : Sp ℂ, ∃ y : x'.P.A.left, x'.P.A.hom y = s ∧ y ∈ Out.nonzeroLocus th₀' :=
    fun s => (x'.th_ne s).imp fun y hy => ⟨hy.1, hle' hy.2⟩
  have hb₀' : IsLieBasis fun i : Fin x'.P.g => v₀ (i.cast hg) ≫ φ.inv :=
    Chart.isLieBasis_iso φ (by simpa using isLieBasis_cast hg hb₀)
  have hv₁' : ∀ i, IsLieComb (M.submatrix (Fin.cast hg) (Fin.cast hg) i)
      (fun i : Fin x'.P.g => v₀ (i.cast hg) ≫ φ.inv) (x'.v i) := fun i => by
    have := isLieComb_comp_cast φ.inv hg (hv₁ (i.cast hg))
    rw [← hvv, Category.assoc, φ.hom_inv_id, Category.comp_id] at this
    exact this
  have hN₀ := (normalAt_scale x.P x.g_pos x.rig x.rig_gen x.th x.th_ne x.v x.basis th₀ hth₀ v₀ hb₀ c⁻¹ M⁻¹
    e₀ hv₀).2.2 τ M a b c hN
  rw [Matrix.nonsing_inv_mul M hM.isUnit, inv_mul_cancel₀ hc] at hN₀
  obtain ⟨u, hu⟩ := (normalAt_one_iff _ _ _ _).1 hN₀
  obtain ⟨z, rfl⟩ := u.ex_onto p
  obtain ⟨m, n, hz⟩ := (hu.2.2.1 (z + z)).1 ((u.ker _).1 (by rw [u.ex_add, ← sq]; exact hp))
  have hz' : z = frac τ 2 m n := by
    rw [frac, ← hz]
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    ring
  subst hz'
  choose a' ha' ka using fun i => exists_half (a i) (hab.1 i) (n i)
  choose b' hb' kb using fun i => exists_half (b i) (hab.2 i) (m i)
  obtain ⟨h', u', -, c', -, -, hc', hΛ, q₄, q₅, q₆⟩ := GlobalTheory.T.thetaNormalForm_translate_halfPeriod hL hU
    ⟨x.P, x.g_pos, x.rig, x.rig_gen, th₀, hth₀, v₀, hb₀⟩
    ⟨x'.P, x'.g_pos, x'.rig, x'.rig_gen, th₀', hth₀', _, hb₀'⟩ x.P.g rfl u τ a b a' b' m n ν hab ⟨ha', hb'⟩ hu ka kb
    ⟨φ, hg, w, mu, rp, hp, hφ, hw, hmu, hrp, fun i => by simp, fun z j k hj hk => by
      have e := hth z j k hj hk
      change gs _ z _ (th₀.f j) = _ * gs _ z _ (th₀'.f k)
      rw [e₀, e₀', gs_mul _ _ _ hj, gs_mul _ _ _ hk, gs_constFn _ _ _ _ hj, gs_constFn _ _ _ _ hk, e,
        Over.w, Category.id_comp, mul_left_comm], r₁, r₂, r₃⟩
  have hN₁ := normalAt_of_param ⟨x'.P, x'.g_pos, x'.rig, x'.rig_gen, th₀', hth₀', _, hb₀'⟩ hg u' hu.1 hu.2.1
    (fun z => (hΛ z).trans (hu.2.2.1 z)) q₄ q₅ q₆
  have hN₂ := (normalAt_scale x'.P x'.g_pos x'.rig x'.rig_gen th₀' hth₀' _ hb₀' x'.th x'.th_ne x'.v x'.basis c _
    e₁' hv₁').2.2 _ _ _ _ _ hN₁
  have hc0 : c' ≠ 0 := by
    rintro rfl
    simp at hc'
  refine ⟨_, _, _, _, _, ⟨fun i => ha' _, fun i => hb' _⟩, mul_ne_zero hc hc0, hN₂, ?_⟩
  have hd : (M.submatrix (Fin.cast hg) (Fin.cast hg)).det = M.det := Matrix.det_submatrix_equiv_self (finCongr hg) M
  rw [Matrix.mul_one, hd, eq_inv_of_mul_eq_one_right hc', mul_pow, div_mul_eq_div_div, div_eq_mul_inv _ (c' ^ 8)]
end GlobalTheory.KeyEq
