-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.abLocus_eq_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:59:17.437792+00:00
-- url     : https://prove2.me/submissions/223ae384-fb16-4a97-bf28-d4d272d8f8c6

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_49.hex_eb.Thm_GlobalTheory_DefiniteAbelian_actsBy_pull
import Theorems.hex_c5.hex_31.Thm_GlobalTheory_DefiniteAbelian_sp_comp
import Theorems.hex_91.hex_94.Thm_GlobalTheory_DefiniteAbelian_actsBy_of_injective
import Theorems.hex_26.hex_07.Thm_GlobalTheory_DefiniteAbelian_actsBy_baseChange
import Theorems.hex_64.hex_24.Thm_GlobalTheory_DefiniteAbelian_isProper_of_actsBy
import Theorems.hex_d9.hex_df.Thm_GlobalTheory_DefiniteAbelian_actsBy_of_detCond
import Theorems.hex_29.hex_27.Thm_GlobalTheory_DefiniteAbelian_exists_w0_relation
import Theorems.hex_3c.hex_14.Thm_GlobalTheory_DefiniteAbelian_exists_specializes
import Theorems.hex_24.hex_4e.Thm_GlobalTheory_DefiniteAbelian_exists_local
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_DefiniteAbelian_isDominant_generic
import Theorems.hex_e5.hex_87.Thm_GlobalTheory_DefiniteAbelian_noetherianSpace_open
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution (hq : D.q = 0) (V : ValuationSubring c.F) (Y : Model Xo c V.subtype) :
    abLocus Y.t.G = Set.univ := by
  obtain ⟨m, hm, hw⟩ := exists_w0_relation H
  let inc := (IntermediateField.inclusion c.le).toRingHom
  let ρ : c.F := inc (baseKA l).ρ
  have hρ : ρ ^ 2 = -(H.d : c.F) := by rw [← map_pow, (baseKA l).ρ_sq, map_neg, map_natCast]
  have hm' : (4 : c.F) * m = 1 + H.d := by exact_mod_cast hm
  let z : c.F := (1 + ρ) / 2
  have hz2 : 2 * z = 1 + ρ := mul_div_cancel₀ _ two_ne_zero
  have hz : z * z + m = z := mul_left_cancel₀ (show (4 : c.F) ≠ 0 by norm_num) (by
    linear_combination (2 * z + ρ - 1) * hz2 + hρ + hm')
  have hzV : z ∈ V := by
    rcases V.mem_or_inv_mem z with h | h
    · exact h
    · by_cases h0 : z = 0
      · rw [h0]; exact V.zero_mem
      · have : z = 1 - m * z⁻¹ := by field_simp; linear_combination hz
        rw [this]
        exact sub_mem (one_mem V) (mul_mem (natCast_mem V m) h)
  have := Y.flat
  have := isDominant_generic V Y.s
  have : IsDominant Y.jQ := ⟨Y.jQ_dense⟩
  have : IsDominant Y.j := inferInstanceAs (IsDominant (_ ≫ _))
  have := noetherianSpace_open Y
  have := Y.t.semi.smooth
  have := Y.t.semi.separated
  have := Y.t.act.hom H.w0
  refine Set.eq_univ_of_forall fun x K _ _ t ⟨pt, hpt⟩ => ?_
  obtain ⟨u, hu⟩ := exists_specializes Y.j x
  let L := AlgebraicClosure ((Xo.XF c).residueField u)
  let y : Sp L ⟶ Xo.XF c := spMap (algebraMap ((Xo.XF c).residueField u) L) ≫ (Xo.XF c).fromSpecResidueField u
  have hy : y (IsLocalRing.closedPoint L) = u := Scheme.fromSpecResidueField_apply u _
  clear_value y
  obtain ⟨R, _, _, i, j, χ, hi, hiy, hjt⟩ := exists_local (y ≫ Y.j) t (by
    have e₁ : (y ≫ Y.j) (IsLocalRing.closedPoint L) = Y.j u :=
      (Scheme.Hom.comp_apply y Y.j _).trans (congrArg Y.j hy)
    have e₂ : t (IsLocalRing.closedPoint K) = x :=
      (congrArg t (Subsingleton.elim (α := PrimeSpectrum K) _ pt)).trans hpt
    rw [e₁, e₂]; exact hu)
  obtain ⟨ga, hga⟩ := Spec.map_surjective (y ≫ pullback.snd Xo.s (spMap inc))
  obtain ⟨b, hb⟩ := Spec.map_surjective (χ ≫ Y.s)
  have hbga : i.comp b.hom = ga.hom.comp V.subtype := by
    have e : spMap (i.comp b.hom) = spMap (ga.hom.comp V.subtype) := by
      rw [← sp_comp, ← sp_comp]
      change spMap i ≫ Spec.map b = Spec.map ga ≫ _
      rw [hb, hga, reassoc_of% hiy, Model.j, Category.assoc, pullback.condition, reassoc_of% Y.jQ_over, Category.assoc]
    exact congrArg (·.hom) (Spec.map_injective e)
  have : CharZero L := (RingHom.charZero_iff ga.hom.injective).1 (inferInstanceAs (CharZero c.F))
  have hdet := (Y.oF.geom L y (ga.hom.comp inc) (by
    rw [pullback.condition, ← Category.assoc, ← hga, ← sp_comp]; rfl)).1
  have h₁ := actsBy_of_detCond D hq _ y _ (ga.hom z)
    (by rw [← map_ofNat ga.hom 2, ← map_mul, hz2, map_add, map_one]; rfl) hdet
  have h₂ : ActsBy Y.t.G (Y.t.act.act H.w0) (spMap i ≫ χ) (i (b.hom ⟨z, hzV⟩)) := by
    rw [hiy, show i (b.hom ⟨z, hzV⟩) = ga.hom z from RingHom.congr_fun hbga ⟨z, hzV⟩]
    exact (actsBy_pull Y.m.cart (Y.m.act H.w0) y _).1 h₁
  have h₃ := actsBy_baseChange j χ _ (actsBy_of_injective i hi χ _ h₂)
  rw [hjt] at h₃
  obtain ⟨T⟩ := Y.t.semi.fibres K t
  exact isProper_of_actsBy T (OAct.pullback t Y.t.G Y.t.act) H.d_prime hm hw _
    ((actsBy_pull (isGrpPullback_pullback Y.t.G t) (pullback.lift_fst _ _ _) _ _).2 (by rwa [Category.id_comp]))
end GlobalTheory.DefiniteAbelian
