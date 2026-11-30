-- Prove2me | solution 1 for GlobalTheory.ChartField.exists_ratio
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:14:17.330914+00:00
-- url     : https://prove2.me/submissions/e9bcd974-2e13-448c-85b8-8808558c90ca

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_3f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioFirstPartialLaw
import Definitions.hex_a3.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameRatioAdjointnessSeries
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SvalValueAt
import Theorems.hex_ae.hex_e2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GaugeR_jetAug_psJet
import Theorems.hex_d7.hex_0b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_comp
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_ChartCmp_FrameRatio_exists_corr_scaled
import Theorems.hex_73.hex_58.Thm_GlobalTheory_ChartCmp_FrameRatio_psJet_surj
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_FrameBiextId_PP_gen
import Theorems.hex_12.hex_92.Thm_GlobalTheory_FrameBiextId_PP_sq
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_FrameBiextId_gm_unit
import Theorems.hex_91.hex_7a.Thm_GlobalTheory_FrameBiextId_jQ_comp
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_ae.hex_e3.Thm_GlobalTheory_FrameBiextId_val_scale
import Theorems.hex_e1.hex_63.Thm_P2M_GlobalTheory_ChartCmp_FrameRatio_comp_psum__249d30ba0974
import Theorems.hex_a3.hex_6a.Thm_P2M_GlobalTheory_ChartCmp_FrameRatio_unit__surj_a33959c60320
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1 Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.ChartField
variable {S : Type} [CommRing S] {d : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} {t : SAB H X0}
  {x0 : Sp S ⟶ X0} {x x' : ∀ m, jOG x0 d m 1 ⟶ t.G}
namespace GlobalTheory.ChartField
theorem _root_.solution (Φ : Q S d 1) (hco : ∀ m n (u : Q S d n), PP m x' u = PP m x (ac Φ u))
    (e : ∀ m, FrTyG t x0 d x m) (e' : ∀ m, FrTyG t x0 d x' m) (he : ∀ m, (e m).IsGen) (he' : ∀ m, (e' m).IsGen)
    (m : ℕ) : ∃ ε : PS S 2 d, IsUnit (MvPowerSeries.constantCoeff ε) ∧
      ∀ n (y : (jOG x0 d m n).left) J, Good t.PP.L y J → ∀ u v : Q S d n,
        VV m y (E2 ε u v) = (ee x' e' y J u v * (ee x e y J (ac Φ u) (ac Φ v))⁻¹).val := by
  let b : Fin 2 → Q S d 2 := ![ac Φ (gen 0), ac Φ (gen 1)]
  have hfam : cφG t ![jptG t x0 d x' m (0 : Fin 2), jptG t x0 d x' m (1 : Fin 2)] =
      fun I => (Formalism.L2.Pj.homAt x0 (jQ m b)).left ≫
        cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)] I := by
    funext I
    rw [cφG, cφG, ← Over.comp_left, FrameRatio.comp_psum']
    congr 2
    funext k
    fin_cases k
    · show jptG t x0 d x' m 0 = _ ≫ jptG t x0 d x m 0
      rw [PP_gen, PP_gen, PP_sq, sq_gen, hco]; rfl
    · show jptG t x0 d x' m 1 = _ ≫ jptG t x0 d x m 1
      rw [PP_gen, PP_gen, PP_sq, sq_gen, hco]; rfl
  obtain ⟨U, hU⟩ := FrameRatio.exists_corr_scaled t.PP.L t.PP.isLB _ _ hfam (cε 2) (e' m)
    (LB.pullGen t.PP.L _ _ (e m) (Formalism.L2.Pj.homAt x0 (jQ m b)).left) (he' m) (DVR.pullGen_isGen _ _ _ _ (he m) _)
  obtain ⟨u, rfl⟩ := FrameRatio.unitΓ_surj U
  obtain ⟨ε, hε⟩ := FrameRatio.psJet_surj m (u : Jet S (Fin 2 × Fin d) m)
  refine ⟨ε, ?_, fun n y J hJ p q => ?_⟩
  · rw [← GaugeR.jetAug_psJet m ε, hε]
    exact u.isUnit.map _
  · have e₀ : val (LB.pullGen t.PP.L (cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (cε 2) (e m)
        (Formalism.L2.Pj.homAt x0 (jQ m b)).left) (Formalism.L2.Pj.homAt x0 (jQ m ![p, q])).left y J =
        ee x e y J (ac Φ p) (ac Φ q) := by
      refine (val_pull hJ _ _ _).trans ?_
      rw [← Over.comp_left, GermD.homAt_comp, jQ_comp]
      refine congrArg (fun a => val (L := t.PP.L)
        (φ := cφG t ![jptG t x0 d x m (0 : Fin 2), jptG t x0 d x m (1 : Fin 2)]) (ε := cε 2) (e m)
        (Formalism.L2.Pj.homAt x0 (jQ m a)).left y J) (funext fun j => ?_)
      fin_cases j
      · exact (sq_ac _ _ _).trans (congrArg (ac Φ) (sq_gen _ _))
      · exact (sq_ac _ _ _).trans (congrArg (ac Φ) (sq_gen _ _))
    have k : ee x' e' y J p q = _ := (val_corr hJ hU (Formalism.L2.Pj.homAt x0 (jQ m ![p, q])).left).trans
      ((val_scale hJ (unitΓ u) _ _).trans (congrArg₂ (· * ·) rfl e₀))
    exact (gm_unit (y := y) u ![p, q] _ hε.symm).symm.trans (congrArg Units.val (eq_mul_inv_of_mul_eq k.symm))
end GlobalTheory.ChartField
