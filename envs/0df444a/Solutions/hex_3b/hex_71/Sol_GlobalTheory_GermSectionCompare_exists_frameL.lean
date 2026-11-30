-- Prove2me | solution 1 for GlobalTheory.GermSectionCompare.exists_frameL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:17:17.640055+00:00
-- url     : https://prove2.me/submissions/1aaf4d62-6dce-4d3e-9d59-de157eed33ba

import Mathlib
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_PrimitiveGermFrames
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c6.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBCorr
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsGermGIffExistsFrame
import Theorems.hex_74.hex_8a.Thm_GlobalTheory_GermSectionCompare_isGen_primEquiv
import Theorems.hex_a7.hex_4c.Thm_GlobalTheory_GermSectionCompare_isGen_frameEquiv
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_32.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_id
import Theorems.hex_44.hex_86.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_sL_copy0
import Theorems.hex_f3.hex_ac.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_sL_copy1
import Theorems.hex_56.hex_57.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_RigidAdjointFrameLaws_comp_lam__d87b039090dc
import Theorems.hex_08.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen_of_isGen
import Theorems.hex_1e.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen_of_isGen
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GermSectionCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws GlobalTheory.IndefiniteRowSideFullHecke.PrimitiveGermFrames Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X₀ : Scheme.{0}} (t : SAB H X₀)
variable {S : Type} [CommRing S] (x : Sp S ⟶ X₀) {d : ℕ}
variable {t x}
variable {j : JetPts t.G x d} (act : 𝓞 E → Germ.Pt S 1 d) (e : FrameFam t.G x t.PP.L j) (w : PrimIso t)
namespace GlobalTheory.GermSectionCompare
theorem _root_.solution (hw : w.IsGen) (he : ∀ m, (e m).IsGen)
    (hA : ∀ m, chartEquiv t x j m ≫ t.act.act H.w0 =
      homAt x (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (act H.w0 p.2)) ≫ chartEquiv t x j m) :
    ∃ eL : FrameL t.G x t.PP.L j, ∀ m, (eL m).IsGen ∧ LB.Gen.Corr t.PP.L _ _ _ _ (eL m)
      (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) := by
  have hL := t.PP.isLB
  have hφ : ∀ (m : ℕ) (I : ULift (Finset (Fin 2))),
      (chartEquiv t x j m).left ≫ cφG t ![𝟙 t.G, t.act.act H.w0] I =
        (homAt x (sL m (act H.w0))).left ≫ cφG t ![jptG t x d (chartEquiv t x j) m (0 : Fin 2),
          jptG t x d (chartEquiv t x j) m (1 : Fin 2)] I := by
    intro m I
    have hpt : (fun i => chartEquiv t x j m ≫ (![𝟙 t.G, t.act.act H.w0] : Fin 2 → (t.G ⟶ t.G)) i) =
        fun i => homAt x (sL m (act H.w0)) ≫ (![jptG t x d (chartEquiv t x j) m (0 : Fin 2),
          jptG t x d (chartEquiv t x j) m (1 : Fin 2)] : Fin 2 → (jOG x d m 2 ⟶ t.G)) i := by
      funext i
      fin_cases i
      · show chartEquiv t x j m ≫ 𝟙 t.G =
          homAt x (sL m (act H.w0)) ≫ homAt x (jetCopy d m (0 : Fin 2)) ≫ chartEquiv t x j m
        rw [Category.comp_id, ← Category.assoc, homAt_comp, sL_copy0, homAt_id, Category.id_comp]
      · show chartEquiv t x j m ≫ t.act.act H.w0 =
          homAt x (sL m (act H.w0)) ≫ homAt x (jetCopy d m (1 : Fin 2)) ≫ chartEquiv t x j m
        rw [← Category.assoc, homAt_comp, sL_copy1, hA m]
    exact (comp_lamφ _ _ I).trans ((congrArg (fun p => lamφ t.G p I) hpt).trans (comp_lamφ _ _ I).symm)
  have hex : ∀ m, ∃ u : LB.Gen (LB.LinComb t.PP.L (Y := (jOG x d m 1).left) (K := Fin 1)
      (fun _ => (chartEquiv t x j m).left) fun _ => (1 : ℤ)), u.IsGen ∧ LB.Gen.Corr t.PP.L _ _ _ _ u
      (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m) := by
    intro m
    have hg : (eLG t x d (chartEquiv t x j) act (frameEquiv t x j e) (primEquiv t w) m).IsGen :=
      DVR.mulGen_isGen_of_isGen _ (DVR.pullGen_isGen_of_isGen _ _ _ ((isGen_primEquiv t w).2 hw) _) _
        (DVR.pullGen_isGen_of_isGen _ _ _ ((isGen_frameEquiv e m).2 (he m)) _)
    obtain ⟨u, hu, hv⟩ := exists_gen hL (K' := Fin 1) (φ' := fun _ => (chartEquiv t x j m).left)
      (ε' := fun _ => (1 : ℤ)) (by
        intro U _ hU
        rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
        simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_one, Category.comp_id, hφ m]
        rw [_root_.mul_assoc, ← Finset.prod_mul_distrib]
        simp only [← zpow_add, neg_add_cancel, zpow_zero, Finset.prod_const_one, _root_.mul_one]) _ hg
    exact ⟨u, hu, corr_of_val hL fun y J hJ => hv _ _ y J hJ⟩
  choose u hu using hex
  exact ⟨u, hu⟩
end GlobalTheory.GermSectionCompare
