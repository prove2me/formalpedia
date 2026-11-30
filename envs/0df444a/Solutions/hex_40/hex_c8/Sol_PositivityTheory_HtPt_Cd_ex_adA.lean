-- Prove2me | solution 1 for PositivityTheory.HtPt.Cd.ex_adA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:59:25.243405+00:00
-- url     : https://prove2.me/submissions/c0fd09d2-0cee-4989-88d6-c955e9a5207a

import Definitions.hex_11.hex_b1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPf
import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_31.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_SpanXLeKerAevalZero
import Definitions.hex_94.hex_64.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdFrame
import Theorems.hex_55.hex_ea.Thm_PositivityTheory_HtPt_Cd_fr_truncA
import Theorems.hex_d3.hex_cd.Thm_PositivityTheory_HtPt_Cd_pair_point_truncation_alt
import Theorems.hex_d9.hex_32.Thm_PositivityTheory_HtPt_Cd_val_fr_oneA
import Theorems.hex_eb.hex_55.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_cgen_isGen
import Theorems.hex_10.hex_a3.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_exists_series
import Theorems.hex_83.hex_4c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_frame_origin_jet_one
import Theorems.hex_30.hex_ed.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pe_pt
import Theorems.hex_b3.hex_c2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pe_trunc
import Theorems.hex_e9.hex_49.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_psIn_succ_sub
import Theorems.hex_d5.hex_01.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_X
import Theorems.hex_6b.hex_e5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_act
import Theorems.hex_b9.hex_5e.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_pt_sub
import Theorems.hex_10.hex_d6.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_scale
import Theorems.hex_31.hex_90.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_wl_pt
import Theorems.hex_93.hex_12.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_eq_zero_of_mem
import Theorems.hex_56.hex_2a.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_coeff_psTrunc
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_36.hex_51.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_wl_pt__555455736850
import Theorems.hex_99.hex_cb.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_to__injective_2d1b9ff55e5a
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {d : ℕ} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t.G.left)} {uvec : κ → Fin d → S}
set_option maxHeartbeats 4000000
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution (hch : IsChartG t x0 d F act tg uvec x) (i0 : t.PP.L.ι) (hi0 : (e0 t x0) ⁻¹ᵁ t.PP.L.U i0 = ⊤) (a : 𝓞 E)
    (wL : LB.Gen (LB.LinComb t.PP.L
      (Sum.elim (cφG t ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)]) (cφG t ![fst t.G t.G ≫ t.act.act a, snd t.G t.G]))
      (Sum.elim (cε 2) fun I => -cε 2 I))) (hwLg : wL.IsGen)
    (hwL0 : ∀ (Z : Scheme.{0}) (r : Z ⟶ (𝟙_ (Over X0)).left) (z : Z) (J : (Z ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J →
      val wL (r ≫ (zz t).left) z J = 1) :
    ∃ ad : MvPowerSeries (Fin 2 × Fin d) S, MvPowerSeries.constantCoeff ad = 1 ∧ ∀ m, ∃ u : (Jet S (Fin 2 × Fin d) m)ˣ,
      (u : Jet S (Fin 2 × Fin d) m) = psJet m ad ∧ LB.Gen.Corr t.PP.L _ _ _ _
        (LB.mulGen t.PP.L _ _ _ _
          (LB.pullGen t.PP.L _ _ wL (lift (jptG t x0 d x m (0 : Fin 2)) (jptG t x0 d x m (1 : Fin 2))).left)
          (peG t x0 d x (frA hch i0 hi0) m ![fun j => psIn d m ![0] (act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)]))
        (scaleGenG t _ _ (unitΓ u) (peG t x0 d x (frA hch i0 hi0) m ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)])) := by
  have hL := t.PP.isLB
  have heg : ∀ m, (frA hch i0 hi0 m).IsGen := fun m => cgen_isGen t.PP.L hL _ _ _ _
  have htr := fr_truncA hch i0 hi0
  have hpe : ∀ m {n : ℕ} (φ : Fin 2 → Fin d → MvPolynomial (Fin n × Fin d) S),
      (peG t x0 d x (frA hch i0 hi0) m φ).IsGen :=
    fun m n φ => ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen _ _ _ _ (heg m) _
  have hXX : ∀ (m : ℕ) {n : ℕ} (k : Fin n) (j : Fin d),
      (MvPolynomial.X (k, j) : MvPolynomial (Fin n × Fin d) S) - MvPolynomial.X (k, j) ∈
        orig S (Fin n × Fin d) ^ (m + 1) := fun m n k j => by simp
  obtain ⟨ad, had⟩ := exists_series t x0 d (n := 2) _ _ _ _
    (fun m => LB.mulGen t.PP.L _ _ _ _
      (LB.pullGen t.PP.L _ _ wL (lift (jptG t x0 d x m (0 : Fin 2)) (jptG t x0 d x m (1 : Fin 2))).left)
      (peG t x0 d x (frA hch i0 hi0) m ![fun j => psIn d m ![0] (act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)]))
    (fun m => ReciprocityTheory.ChartRestriction.G.DVR.mulGen_isGen _ _ _ _ _ _ _ (ReciprocityTheory.ChartRestriction.G.DVR.pullGen_isGen _ _ _ _ hwLg _)
      (hpe m _))
    (fun m => peG t x0 d x (frA hch i0 hi0) m
      ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)])
    (fun m => hpe m _)
    (fun m U _ h => by
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, wl_pt, wl_pt', pe_pt, pt_sub, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, pt_X, pt_act hch, zpow_neg, Finset.prod_inv_distrib]
      simp only [inv_mul_cancel_right])
    (fun m y J hJ => (val_mul hJ _ _ _).trans (Eq.trans (congrArg₂ (· * ·)
      ((val_pull hJ _ _ _).trans ((congrArg (fun r => val wL r y J) (pair_point_truncation_alt hch m)).trans (val_pull hJ _ _ _).symm))
      (pe_trunc t x0 d htr
        (fun m => ![fun j => psIn d m ![0] (act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)])
        (fun m i j => by fin_cases i; exacts [psIn_succ_sub m _ _, hXX m _ j]) m y J hJ))
      (val_mul hJ _ _ _).symm))
    (fun m y J hJ => pe_trunc t x0 d htr
      (fun m => ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d m ![1] (act (H.bar a) j)])
      (fun m i j => by fin_cases i; exacts [hXX m _ j, psIn_succ_sub m _ _]) m y J hJ)
  have hx0 : x 0 = 1 := frame_origin_jet_one hch
  have hj0 : ∀ {n : ℕ} (i : Fin n), jptG t x0 d x 0 i = 1 := fun i => by
    rw [jptG, hx0]
    exact map_one (preHom _)
  have hadc : MvPowerSeries.constantCoeff ad = 1 := by
    obtain ⟨u, hu, hc⟩ := had 0
    have hU : unitΓ u = 1 := by
      refine unit_ext (V := ⊤) fun y _ => ?_
      choose I hI using fun χ : (jOG x0 d 0 2).left ⟶ t.G.left => exists_chart hL (χ y)
      have e1 := (val_corr hI hc (𝟙 _)).trans (val_scale t _ _ _ _ _ y I hI)
      have hl : (𝟙 _ ≫ (lift (jptG t x0 d x 0 (0 : Fin 2)) (jptG t x0 d x 0 (1 : Fin 2))).left) =
          ((𝟙 _ ≫ (toUnit (jOG x0 d 0 2)).left) ≫ (zz t).left) := by
        rw [Category.id_comp, Category.id_comp, ← Over.comp_left, comp_lift, hj0, hj0]
        rfl
      have hA1 : val (LB.pullGen t.PP.L _ _ wL (lift (jptG t x0 d x 0 (0 : Fin 2)) (jptG t x0 d x 0 (1 : Fin 2))).left)
          (𝟙 _) y I = 1 := by
        refine (val_pull hI _ _ _).trans ?_
        rw [hl]
        exact hwL0 _ _ y I hI
      have hA2 : val (peG t x0 d x (frA hch i0 hi0) 0
          ![fun j => psIn d 0 ![0] (act a j), fun j => MvPolynomial.X ((1 : Fin 2), j)]) (𝟙 _) y I = 1 :=
        (val_pull hI _ _ _).trans ((congrArg (fun r => val (frA hch i0 hi0 0) r y I) (Category.id_comp _)).trans
          (val_fr_oneA hch i0 hi0 0 (T := jOG x0 d 0 2) _ (1 ≫ t.act.act a) 1
            (by rw [pt_sub]; simp only [Matrix.cons_val_zero]; rw [pt_act hch, hj0])
            (by rw [pt_sub]; simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]; rw [pt_X, hj0]) (Or.inr rfl) y I hI))
      have hB : val (peG t x0 d x (frA hch i0 hi0) 0
          ![fun j => MvPolynomial.X ((0 : Fin 2), j), fun j => psIn d 0 ![1] (act (H.bar a) j)]) (𝟙 _) y I = 1 :=
        (val_pull hI _ _ _).trans ((congrArg (fun r => val (frA hch i0 hi0 0) r y I) (Category.id_comp _)).trans
          (val_fr_oneA hch i0 hi0 0 (T := jOG x0 d 0 2) _ 1 (1 ≫ t.act.act (H.bar a))
            (by rw [pt_sub]; simp only [Matrix.cons_val_zero]; rw [pt_X, hj0])
            (by rw [pt_sub]; simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]; rw [pt_act hch, hj0]) (Or.inl rfl)
            y I hI))
      rw [val_mul hI, hA1, hA2, hB, _root_.one_mul, _root_.mul_one] at e1
      rw [map_one]
      exact e1.symm
    have hu1 : (u : Jet S (Fin 2 × Fin d) 0) = 1 := by
      apply toΓ_injective
      rw [map_one]
      exact congrArg Units.val hU
    show MvPowerSeries.coeff 0 ad = 1
    rw [← coeff_psTrunc 0 ad 0 le_rfl]
    have h0 := hu.symm.trans hu1
    rw [psJet, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at h0
    have h1 := coeff_eq_zero_of_mem h0 (e := 0) (by simp)
    rw [MvPolynomial.coeff_sub, sub_eq_zero, MvPolynomial.coeff_one, if_pos rfl] at h1
    exact h1
  exact ⟨ad, hadc, had⟩
end PositivityTheory.HtPt.Cd
