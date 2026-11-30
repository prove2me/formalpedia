-- Prove2me | solution 1 for GlobalTheory.FrameCompare.exists_rigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:22:55.282857+00:00
-- url     : https://prove2.me/submissions/0a59bd80-b8e0-45dc-9e14-03d251c3595b

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_7e.hex_a0.Thm_GlobalTheory_FrameCompare_formEq_pad
import Theorems.hex_c0.hex_75.Thm_GlobalTheory_FrameCompare_prod_ad
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
variable (t)
namespace GlobalTheory.FrameCompare
theorem _root_.solution (a : 𝓞 E) (wL : AdTy t a) (hw : wL.IsGen) : ∃ w' : AdTy t a, (w'.IsGen ∧ AdRigid t a w') ∧
    ∀ {T : Over X0} (p q : T ⟶ t.G) (z : T.left) (J : (T.left ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J →
      val₂ w' z J p q = val₂ wL z J p q * ((val₂ wL z J p 1)⁻¹ * ((val₂ wL z J 1 q)⁻¹ * val₂ wL z J (1 : T ⟶ t.G) 1)) := by
  have hL := t.PP.isLB
  have := t.act.hom
  have r1 : ∀ {T : Over X0} (p : T ⟶ t.G) (U : Type) [CommGroup U] (h : (T.left ⟶ t.G.left) → U),
      ∏ i, h ((lift p 1).left ≫ Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)])
        (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]) i) ^ Sum.elim (cε 2) (fun I => -cε 2 I) i = 1 :=
    fun p U _ h => (prod_ad t a p 1 U h).trans (by simp [MonObj.one_comp])
  have r2 : ∀ {T : Over X0} (q : T ⟶ t.G) (U : Type) [CommGroup U] (h : (T.left ⟶ t.G.left) → U),
      ∏ i, h ((lift 1 q).left ≫ Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)])
        (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]) i) ^ Sum.elim (cε 2) (fun I => -cε 2 I) i = 1 :=
    fun q U _ h => (prod_ad t a 1 q U h).trans (by
      simp only [MonObj.one_comp, _root_.one_mul]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv, ofMul_one]
      abel)
  obtain ⟨w', hw', hv⟩ := exists_gen hL
    (φ' := Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)])
      (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G])) (ε' := Sum.elim (cε 2) fun I => -cε 2 I)
    (formEq_pad _ _ _ _ _ (r1 (fst t.G t.G)) (r2 (snd t.G t.G)) (r1 1))
    (LB.mulGen t.PP.L _ _ _ _ wL (LB.mulGen t.PP.L _ _ _ _
      (LB.invGen t.PP.L _ _ (LB.pullGen t.PP.L _ _ wL (lift (fst t.G t.G) 1).left))
      (LB.mulGen t.PP.L _ _ _ _ (LB.invGen t.PP.L _ _ (LB.pullGen t.PP.L _ _ wL (lift 1 (snd t.G t.G)).left))
        (LB.pullGen t.PP.L _ _ wL (lift (1 : t.G ⊗ t.G ⟶ t.G) 1).left))))
    (mulGen_isGen _ _ _ _ _ _ _ hw (mulGen_isGen _ _ _ _ _ _ _ (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hw _))
      (mulGen_isGen _ _ _ _ _ _ _ (invGen_isGen _ _ _ _ (pullGen_isGen _ _ _ _ hw _)) (pullGen_isGen _ _ _ _ hw _))))
  have key : ∀ {T : Over X0} (p q : T ⟶ t.G) (z : T.left) (J : (T.left ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J →
      val₂ w' z J p q = val₂ wL z J p q *
        ((val₂ wL z J p 1)⁻¹ * ((val₂ wL z J 1 q)⁻¹ * val₂ wL z J (1 : T ⟶ t.G) 1)) := fun p q z J hJ => by
    refine (hv _ (lift p q).left z J hJ).trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl
      ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_inv _ _).trans (congrArg (·⁻¹) ((val_ros _ _ hJ _ _).trans ?_)))
        ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ((val_inv _ _).trans (congrArg (·⁻¹) ((val_ros _ _ hJ _ _).trans ?_)))
          ((val_ros _ _ hJ _ _).trans ?_)))))))
    · rw [lift_fst, MonObj.comp_one]
    · rw [lift_snd, MonObj.comp_one]
    · rw [MonObj.comp_one]
  refine ⟨w', ⟨hw', corr_of_val hL fun y J hJ => ?_, corr_of_val hL fun y J hJ => ?_⟩, key⟩
  · refine (val_ros w' (𝟙 t.G) hJ _ _).trans (Eq.trans ?_ (val_one _).symm)
    rw [MonObj.comp_one, key _ _ y J hJ]; simp
  · refine (val_ros w' (𝟙 t.G) hJ _ _).trans (Eq.trans ?_ (val_one _).symm)
    rw [MonObj.comp_one, key _ _ y J hJ]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_one]
    abel
end GlobalTheory.FrameCompare
