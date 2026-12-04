-- Prove2me | solution 1 for GlobalTheory.ConstLie.eq_of_lieImg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:51:43.83431+00:00
-- url     : https://prove2.me/submissions/391817d8-dd8c-4175-bc3e-81c24c24ec70

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_2a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentEqFormalPointTransported
import Definitions.hex_ca.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantTangentReductionEqOrigin
import Definitions.hex_cc.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueTorusExtensionPointOfGroupPoint
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Theorems.hex_0a.hex_49.Thm_GlobalTheory_ConstLie_Through_genRelR
import Theorems.hex_32.hex_0e.Thm_P2M_GlobalTheory_ConstLie_spMap_comp__3c46dab742c0
import Theorems.hex_90.hex_dc.Thm_GlobalTheory_ConstLie_span_X_ne_top
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_7c.hex_43.Thm_GlobalTheory_ConstTanFormal_corr_of_genRelR
import Theorems.hex_14.hex_b3.Thm_GlobalTheory_ConstTanFormal_dualMapR_surjective
import Theorems.hex_cf.hex_ea.Thm_GlobalTheory_ConstTanFormal_ker_dualMapR_mk
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_ConstTan_dualMapR_eps
import Theorems.hex_81.hex_22.Thm_GlobalTheory_ConstTan_dualMapR_inl
import Theorems.hex_f2.hex_a2.Thm_GlobalTheory_ConstTan_isLocalRing_dual
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_52.hex_04.Thm_GlobalTheory_FormalPoint_IsPointOf_comp_fstG_eq
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_83.hex_62.Thm_GlobalTheory_hom_ext_of_isHausdorff
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ConstLie
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open GlobalTheory.ConstTan GlobalTheory.FormalPoint
open PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {A : Type} [CommRing A] [IsDomain A] [IsLocalRing A] {b : O →+* A} {a : ArcIn Dw l β A b}
  {χ : Sp A⟦X⟧ ⟶ Y.X} {W : Wit Y a χ} {ν : Out.GtPt a.D₀ (epsR A)} {g : Out.GtPt W.P.D.toPre (epsR A⟦X⟧)}
namespace GlobalTheory.ConstLie
theorem _root_.solution [IsHausdorff ((Ideal.span {(X : A⟦X⟧)}).map (algebraMap A⟦X⟧ (DualNumber A⟦X⟧)))
      (DualNumber A⟦X⟧)] (hT : Through W.w W.e (spMap (dualMapR (C (R := A)))) ν g) {v v' : epsR A⟦X⟧ ⟶ W.t.G}
    (hv : IsPointOf W.P.U.toUnifPre g v) (hD : LieImg W ν v') : v' = v := by
  have := isLocalRing_dual A⟦X⟧
  let I : Ideal A⟦X⟧ := Ideal.span {X}
  refine Over.OverMorphism.ext (hom_ext_of_isHausdorff (I.map (algebraMap A⟦X⟧ (DualNumber A⟦X⟧))) fun e => ?_)
  have : IsLocalRing (A⟦X⟧ ⧸ I ^ (e + 1)) := isLocalRing_quotient_pow (span_X_ne_top (A := A)) e
  have := isLocalRing_dual (A⟦X⟧ ⧸ I ^ (e + 1))
  let ρ : DualNumber A⟦X⟧ →+* DualNumber (A⟦X⟧ ⧸ I ^ (e + 1)) := dualMapR (Ideal.Quotient.mk _)
  let s : Sp (DualNumber (A⟦X⟧ ⧸ I ^ (e + 1))) ⟶ Sp (A⟦X⟧ ⧸ I ^ (e + 1)) := spMap (algebraMap _ _)
  have hs : s ≫ Out.thick A⟦X⟧ I e = spMap ρ ≫ (epsR A⟦X⟧).hom :=
    (spMap_comp' _ _).trans ((congrArg spMap
      (RingHom.ext fun r => (dualMapR_inl (Ideal.Quotient.mk (I ^ (e + 1))) r).symm)).trans (spMap_comp' _ _).symm)
  let xe : Sp (DualNumber (A⟦X⟧ ⧸ I ^ (e + 1))) ⟶ (Out.thickObj A⟦X⟧ I e W.t.G).left :=
    pullback.lift (spMap ρ ≫ v'.left) s (by rw [Category.assoc, Over.w v', hs])
  have hx : xe ≫ (Out.fstG I e W.t.G).left = spMap ρ ≫ v'.left := pullback.lift_fst _ _ _
  have hx' : xe ≫ ((Over.map (Out.thick A⟦X⟧ I e)).obj (Out.thickObj A⟦X⟧ I e W.t.G)).hom =
      spMap ρ ≫ (epsR A⟦X⟧).hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pullback.lift_snd _ _ _)).trans hs)
  have hκ := spMap_comp' (dualMapR (C (R := A))) ρ
  have h' := hD e ρ (ρ.comp (dualMapR (C (R := A)))) xe (dualMapR_inl _) (dualMapR_eps _)
    (fun r => (congrArg ρ (dualMapR_inl _ r)).trans (dualMapR_inl _ _))
    ((congrArg ρ (dualMapR_eps _)).trans (dualMapR_eps _)) (pullback.lift_snd _ _ _) hx
  have hb : xe ≫ (W.P.U.gt e).pG.left = spMap ρ ≫ g.b.left := by
    refine W.spec.1.1.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans (((Category.assoc _ _ _).symm.trans ((h' 0).1 2)).trans ?_)
      exact (congrArg (· ≫ _) hκ.symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (spMap ρ ≫ ·) ((hT 0).1 2).symm).trans (Category.assoc _ _ _).symm))
    · rw [Category.assoc, Category.assoc, Over.w, Over.w]
      exact hx'
  have hg : ∀ x, GenRelR W.w (g.s (W.e x)) (LB.pullGen _ _ _ (ν.s x) (𝟙 _ ≫ spMap (dualMapR (C (R := A))))) :=
    fun x => hT.genRelR W.spec.2.1 (𝟙 _) x (g.isGen _) (fun k => (Category.id_comp _).symm) fun _ _ => rfl
  have hC : HasCoords W.P.U.toUnifPre e g (spMap ρ) xe := ⟨hb, fun y => by
    obtain ⟨x, rfl⟩ := W.e.surjective y
    exact ConstTanFormal.corr_of_genRelR W.spec.2.1 W.P.D.toPre.P.isLB a.D₀.P.isLB (g.isGen _)
      (DVR.pullGen_isGen _ _ _ _ ((W.P.U.gt e).t_gen _) xe) (ν.isGen x)
      ((congrArg (spMap ρ ≫ ·) (Category.id_comp _)).trans hκ)
      (fun k => ((TorusCoord.comp_eq_of_left g.b (W.P.U.gt e).pG (spMap ρ) xe hb.symm).1 _ k).symm) (hg x) (h' x)⟩
  have key : spMap ρ ≫ v'.left = spMap ρ ≫ v.left := hx.symm.trans (hv.comp_fstG_eq hC)
  have hk : RingHom.ker ρ ≤ RingHom.ker (Ideal.Quotient.mk (I.map (algebraMap A⟦X⟧ (DualNumber A⟦X⟧)) ^ (e + 1))) := by
    rw [Ideal.mk_ker, ← Ideal.map_pow]
    exact ConstTanFormal.ker_dualMapR_mk _
  have hρ : Function.Surjective ρ := ConstTanFormal.dualMapR_surjective Ideal.Quotient.mk_surjective
  have hl := ρ.liftOfSurjective_comp hρ ⟨_, hk⟩
  have e₁ : adicLevelι (I.map (algebraMap A⟦X⟧ (DualNumber A⟦X⟧))) (e + 1) =
      spMap (ρ.liftOfSurjective hρ ⟨_, hk⟩) ≫ spMap ρ := by
    rw [spMap_comp', hl]
  rw [e₁, Category.assoc, Category.assoc, key]
end GlobalTheory.ConstLie
