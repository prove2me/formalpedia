-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.unit_second_axis_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:57:46.799623+00:00
-- url     : https://prove2.me/submissions/2cff5226-022e-4c64-baa0-2badf88f97a4

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
import Theorems.hex_77.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_double_substitution_second_axis
import Theorems.hex_e6.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_cubeF_pre
import Theorems.hex_39.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_tr_axis
import Theorems.hex_c8.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_val_corr_pull
import Theorems.hex_dc.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_of_gm
import Theorems.hex_e4.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_ax_zero1
import Theorems.hex_53.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FrRatio_gm_map
import Theorems.hex_a0.hex_79.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cube_one_right
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FrRatio
open ReciprocityTheory.ChartRestriction.G.DVR (pullGen_isGen)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X : Scheme.{0}}
  {t : SAB H X} {k : Type} [Field k] {x : Sp k ⟶ X} {Q : AbQuot t x} {d d' : ℕ}
  (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d')
  (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)) (Qs : Fin d' → PS k 1 d)
variable {g gB Qs}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
theorem _root_.solution (hQ : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0) (m : ℕ) (U : (Jet k (Fin 2 × Fin d) m)ˣ)
    (h : TrG g gB w Qs m (unitΓ U⁻¹)) : jAx1 k d m (U : Jet k (Fin 2 × Fin d) m) = 1 := by
  have hL := t.PP.isLB
  have hM := Q.tB.PP.isLB
  let σ := jAx1 k d m
  have key : Units.map (σ : Jet k (Fin 2 × Fin d) m →* Jet k (Fin 1 × Fin d) m) U⁻¹ = 1 := by
    refine of_gm _ _ fun y => ?_
    refine (gm_map (x0 := x) σ U⁻¹ y).symm.trans ?_
    have h1 : unitΓ (1 : (Jet k (Fin 1 × Fin d) m)ˣ) = 1 := map_one _
    rw [h1, map_one]
    choose JL hJL using fun χ : (Sp (Jet k (Fin 1 × Fin d) m) ⟶ t.G.left) => exists_chart hL (χ y)
    choose JM hJM using fun χ : (Sp (Jet k (Fin 1 × Fin d) m) ⟶ Q.tB.G.left) => exists_chart hM (χ y)
    refine tr_axis w h (homAt x σ).left y JL JM hJL hJM ?_ ?_ ?_
    · have := val_corr_pull hJL (g.axes m).2 (𝟙 _)
      rw [Category.id_comp] at this
      exact this.trans (val_one _)
    · have hs : (homAt x σ).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left =
          (homAt (𝟙 (Sp k)) (sub1 Qs m)).left ≫ (homAt (𝟙 (Sp k)) (jAx1 k d' m)).left := by
        show (homAt (𝟙 (Sp k)) σ).left ≫ _ = _
        simp only [← Over.comp_left, homAt_comp]
        rw [show σ = jAx1 k d m from rfl, double_substitution_second_axis Qs hQ]
      have e1 : val (bG gB Qs m) (homAt x σ).left y JM =
          val (gB.e m) ((homAt x σ).left ≫ (homAt (𝟙 (Sp k)) (sub2 Qs m)).left) y JM := val_pull hJM _ _ _
      rw [e1, hs]
      exact (val_corr_pull hJM (gB.axes m).2 _).trans (val_one _)
    · have hv : (fun i => homAt x σ ≫ xsG g m i) = ![homAt x σ ≫ jptG t x d g.x m (0 : Fin 2), 1] :=
        funext (Fin.forall_fin_two.2 ⟨rfl, ax_zero1 m⟩)
      simp only [cubeF_pre t x σ, hv]
      exact cube_one_right t (fun p => wv w (fibPt t x p).left y JL JM) _
  have h2 : (Units.map (σ : Jet k (Fin 2 × Fin d) m →* Jet k (Fin 1 × Fin d) m) U)⁻¹ = 1 := by
    rw [← map_inv, key]
  exact congrArg Units.val (inv_eq_one.1 h2)
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
