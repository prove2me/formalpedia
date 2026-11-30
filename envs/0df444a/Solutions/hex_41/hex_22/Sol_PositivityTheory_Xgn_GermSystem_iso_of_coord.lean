-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.iso_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:05:43.566221+00:00
-- url     : https://prove2.me/submissions/f24d9f22-5643-48c4-b21c-bf735e3c6010

import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_eb.hex_a1.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ActGeneratorZero
import Theorems.hex_83.hex_1a.Thm_PositivityTheory_Xgn_GermSystem_act_generator_zero
import Theorems.hex_a1.hex_03.Thm_PositivityTheory_Xgn_GermSystem_ac_zero
import Theorems.hex_ac.hex_1f.Thm_PositivityTheory_Xgn_GermSystem_PP_coord
import Theorems.hex_f2.hex_f1.Thm_PositivityTheory_Xgn_GermSystem_coord_op
import Theorems.hex_40.hex_35.Thm_PositivityTheory_Xgn_GermSystem_coord_ac
import Theorems.hex_ac.hex_c3.Thm_PositivityTheory_Xgn_GermSystem_coord_inv
import Theorems.hex_5d.hex_15.Thm_PositivityTheory_Xgn_GermSystem_LamEq_dL
import Theorems.hex_50.hex_47.Thm_PositivityTheory_Xgn_GermSystem_exists_dA
import Theorems.hex_61.hex_26.Thm_P2M_PositivityTheory_Xgn_GermSystem_val__eq_92def5c522bc
import Theorems.hex_3a.hex_9d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_VV_ext
import Theorems.hex_95.hex_c1.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_VV_mul
import Theorems.hex_36.hex_cd.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_VV_one
import Theorems.hex_ef.hex_27.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_dict_ax
import Theorems.hex_10.hex_9d.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_dict_sy
import Theorems.hex_e4.hex_27.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_frame_biext_dictionary_first_partial_law
import Theorems.hex_03.hex_05.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_frame_biext_dictionary_second_partial_law
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_59.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_ac_val
import Theorems.hex_c2.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_b8.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtThreePoints_genericPoints
import Theorems.hex_05.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_eq_ev
import Theorems.hex_17.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtTwoPoints_genericPoints
import Theorems.hex_8b.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_gen_val
import Theorems.hex_0a.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_op_val
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory.HtPt.Cd
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.TB.Canon Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdAd
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw comp1)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X0 : Scheme.{0}}
  {t : SAB H X0} {S : Type} [CommRing S] {x : Sp S ⟶ X0} {d n : ℕ}
variable (g g₂ : GermAt t x d)
variable {g g₂} {φ : Q S d 1} (hφ : ∀ m, g₂.x m = PP m g.x φ)
include hφ
set_option maxHeartbeats 2000000
namespace PositivityTheory.Xgn.GermSystem
theorem _root_.solution (hs : ∀ a : 𝓞 E, star a = H.bar a) (hp : PowFns t) {ψ : Q S d 1}
    (hψ : ∀ m, g.x m = PP m g₂.x ψ) {lam : PS S 2 d} (hl : LamEq g g₂ φ lam) :
    GlobalTheory.CompanionTheory.Ar.Conj.IsIso g.B g₂.B φ.1 ψ.1 lam := by
  have hL := t.PP.isLB
  have dL : ∀ {n m} {y : (jOG x d m n).left} {J}, Good t.PP.L y J → ∀ u v : Q S d n,
      VV m y (E2 lam u v) = (ee g₂.x g₂.e y J u v * (ee g.x g.e y J (ac φ u) (ac φ v))⁻¹).val :=
    fun hJ u v => hl.dL hJ u v
  have g2 : ∀ f : PS S 2 d, ev (n := 2) ![pt S d 0, pt S d 1] f = f := fun f =>
    (formalSeriesValueAtTwoPoints_eq_ev f (gen 0) (gen 1)).symm.trans (formalSeriesValueAtTwoPoints_genericPoints f)
  have g3 : ∀ f : PS S 3 d, ev (n := 3) ![pt S d 0, pt S d 1, pt S d 2] f = f := fun f =>
    (formalSeriesValueAtThreePoints_eq_ev f (gen 0) (gen 1) (gen 2)).symm.trans (formalSeriesValueAtThreePoints_genericPoints f)
  refine ⟨φ.2, ψ.2, coord_inv hφ hψ, coord_inv hψ hφ, ⟨?_, ?_⟩, ?_, fun a => ?_, ?_, ?_, ?_, fun a => ?_⟩
  · have : E2 lam (0 : Q S d 1) (gen 0) = 1 := VV_ext (x0 := x) hL fun m y J hJ => by
      rw [dL hJ, VV_one, ac_zero, (dict_ax hJ g.axes _).1, (dict_ax hJ g₂.axes _).1]; simp
    exact (formalSeriesValueAtTwoPoints_eq_ev lam (0 : Q S d 1) (gen 0)).symm.trans this
  · have : E2 lam (gen 0 : Q S d 1) 0 = 1 := VV_ext (x0 := x) hL fun m y J hJ => by
      rw [dL hJ, VV_one, ac_zero, (dict_ax hJ g.axes _).2, (dict_ax hJ g₂.axes _).2]; simp
    exact (formalSeriesValueAtTwoPoints_eq_ev lam (gen 0 : Q S d 1) 0).symm.trans this
  · have := congrArg Subtype.val (coord_op hφ (gen 0 : Q S d 2) (gen 1))
    simpa only [op_val, ac_val, gen_val] using this
  · have := coord_ac hφ a (gen 0 : Q S d 1)
    rw [act_generator_zero, act_generator_zero] at this
    simpa only [ac_val] using congrArg Subtype.val this
  · have : E3 g₂.B.ph1 (gen 0 : Q S d 3) (gen 1) (gen 2) * E2 lam (op (FQ g₂.B.G) (gen 0) (gen 1)) (gen 2) =
        E2 lam (gen 0) (gen 2) * E2 lam (gen 1) (gen 2) *
          E3 g.B.ph1 (ac φ (gen 0)) (ac φ (gen 1)) (ac φ (gen 2)) := VV_ext (x0 := x) hL fun m y J hJ => by
      simp only [VV_mul, frame_biext_dictionary_first_partial_law hJ g.frame, frame_biext_dictionary_first_partial_law hJ g₂.frame, dL hJ, ← Units.val_mul]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [PP_coord hφ, coord_op hφ, ofMul_mul, ofMul_inv]
      abel
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, ac_val, gen_val, g3] using this
  · have : E3 g₂.B.ph2 (gen 0 : Q S d 3) (gen 1) (gen 2) * E2 lam (gen 0) (op (FQ g₂.B.G) (gen 1) (gen 2)) =
        E2 lam (gen 0) (gen 1) * E2 lam (gen 0) (gen 2) *
          E3 g.B.ph2 (ac φ (gen 0)) (ac φ (gen 1)) (ac φ (gen 2)) := VV_ext (x0 := x) hL fun m y J hJ => by
      simp only [VV_mul, frame_biext_dictionary_second_partial_law hJ g.frame, frame_biext_dictionary_second_partial_law hJ g₂.frame, dL hJ, ← Units.val_mul]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [PP_coord hφ, coord_op hφ, ofMul_mul, ofMul_inv]
      abel
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, ac_val, gen_val, g3] using this
  · have : E2 g₂.B.sy (gen 0 : Q S d 2) (gen 1) * E2 lam (gen 0) (gen 1) =
        E2 g.B.sy (ac φ (gen 0)) (ac φ (gen 1)) * E2 lam (gen 1) (gen 0) := VV_ext (x0 := x) hL fun m y J hJ => by
      simp only [VV_mul, dict_sy hJ g.frame, dict_sy hJ g₂.frame, dL hJ, ← Units.val_mul]
      refine congrArg Units.val (Additive.ofMul.injective ?_)
      simp only [ofMul_mul, ofMul_inv]
      abel
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, ac_val, gen_val, g2] using this
  · obtain ⟨w, hw, dA, h1⟩ := exists_dA hs g a
    obtain ⟨w₂, hw₂, dA₂, h1₂⟩ := exists_dA hs g₂ a
    have : E2 (g₂.B.ad a) (gen 0 : Q S d 2) (gen 1) * E2 lam (gen 0) (ac (AQ g₂.B.A (star a)) (gen 1)) =
        E2 lam (ac (AQ g₂.B.A a) (gen 0)) (gen 1) * E2 (g.B.ad a) (ac φ (gen 0)) (ac φ (gen 1)) :=
      VV_ext (x0 := x) hL fun m y J hJ => by
        simp only [VV_mul, dA hJ, dA₂ hJ, dL hJ, ← Units.val_mul]
        refine congrArg Units.val (Additive.ofMul.injective ?_)
        simp only [PP_coord hφ, coord_ac hφ, ofMul_mul, ofMul_inv]
        rw [val₂_eq hp hw₂ hw hJ (h1₂ hJ) (h1 hJ)]
        abel
    simpa only [formalSeriesValueAtTwoPoints_eq_ev, formalSeriesValueAtThreePoints_eq_ev, op_val, ac_val, gen_val, g2] using this
end PositivityTheory.Xgn.GermSystem
