-- Prove2me | solution 1 for GlobalTheory.AnValSecondLaw.second_law
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:00:51.462832+00:00
-- url     : https://prove2.me/submissions/77ad3849-8445-4904-bb7b-aadb64925c75

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_63.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBase
import Definitions.hex_2a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CubicalReadingOneAnalyticFrame
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_de.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProducts
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_b3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameSecondPartialLawTrivial
import Theorems.hex_b6.hex_59.Thm_GlobalTheory_AnValSecondLaw_jetN_coord
import Theorems.hex_dc.hex_c2.Thm_GlobalTheory_AnValSecondLaw_jetN_coord_add
import Theorems.hex_46.hex_2c.Thm_GlobalTheory_AnValSecondLaw_psIn_add
import Theorems.hex_2f.hex_d3.Thm_GlobalTheory_AnValSecondLaw_sameSum_of_jetMap
import Theorems.hex_7a.hex_f4.Thm_GlobalTheory_AnValSecondLaw_count
import Theorems.hex_53.hex_6a.Thm_GlobalTheory_AnValSecondLaw_jetRd_scale_one
import Theorems.hex_1e.hex_9f.Thm_GlobalTheory_AnValSecondLaw_jetRd_pe_two
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_AnValSecondLaw_jetRd_cube
import Theorems.hex_0d.hex_fa.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psJet_one
import Theorems.hex_ed.hex_0e.Thm_GlobalTheory_AnVal_JetCorr_corr_of_jetRd
import Theorems.hex_03.hex_64.Thm_GlobalTheory_AnVal_jetPts_jetMap
import Theorems.hex_a4.hex_c6.Thm_GlobalTheory_AnVal_jetRd_mul_inv_pow
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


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
open GlobalTheory GlobalTheory.AnValSecondLaw
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
attribute [local instance] Over.cartesianMonoidalCategory
open scoped ContDiff
namespace GlobalTheory.AnValSecondLaw
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [Algebra c.F ℂ] [StarRing (𝓞 E)] (y : FrPt Xo c ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (el : Fin g ≃ Lt1 Dw) (Φ : AnPt y g ty el), Φ.toAnFr.Imm → ∀ e : ∀ m, FrTy y g Φ.jx m, Φ.IsAnE e → ∀ m, ∃ u : (Jet ℂ (Fin 3 × Fin g) m)ˣ, (u : Jet ℂ (Fin 3 × Fin g) m) = psJet m (anFB ty).ph2 ∧ LB.Gen.Corr Xo.univ.t.PP.L _ _ _ _ (LB.pullGen Xo.univ.t.PP.L (thφ Xo.univ.t.G (x3 Xo.univ.t.G)) thε Xo.univ.t.cub.t (lift (jpt y g Φ.jx m (1 : Fin 3)) (lift (jpt y g Φ.jx m (2 : Fin 3)) (jpt y g Φ.jx m (0 : Fin 3)))).left) (scaleGen _ _ (unitΓ u) (LB.mulGen Xo.univ.t.PP.L _ _ _ _ (pe y g Φ.jx e m ![fun j => MvPolynomial.X ((0 : Fin 3), j), fun j => psIn g m ![1, 2] ((anFB ty).G.F j)]) (LB.mulGen Xo.univ.t.PP.L _ _ _ _ (LB.invGen Xo.univ.t.PP.L _ _ (pe y g Φ.jx e m ![fun j => MvPolynomial.X ((0 : Fin 3), j), fun j => MvPolynomial.X ((1 : Fin 3), j)])) (LB.invGen Xo.univ.t.PP.L _ _ (pe y g Φ.jx e m ![fun j => MvPolynomial.X ((0 : Fin 3), j), fun j => MvPolynomial.X ((2 : Fin 3), j)]))))) := by
  intro E _ _ _ H Dw l Xo c _ _ y g ty el Φ himm e he m
  refine ⟨1, by rw [show (anFB ty).ph2 = 1 from rfl, FBIdJet.psJet_one, Units.val_one], ?_⟩
  rw [jetRd_scale_one]
  have hp := (GlobalTheory.AnVal.jetPts_jetMap E H Dw l Xo c y g ty el Φ 3 m).1
  have hL := jetRd_cube Φ m _ _ _ _ _ _ (hp 1) (hp 2) (hp 0)
  have hX : ∀ (i : Fin 3) (j : Fin g), (Ideal.Quotient.mk _ (MvPolynomial.X (i, j) -
      MvPolynomial.C (MvPolynomial.constantCoeff (MvPolynomial.X (i, j) : MvPolynomial (Fin 3 × Fin g) ℂ))) :
      Jet ℂ (Fin 3 × Fin g) m) = jetN m (fun w => (LinearMap.proj i : (Fin 3 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) w j) := by
    intro i j
    simp only [LinearMap.proj_apply]
    rw [jetN_coord]
    simp
  have hF : ∀ j, (Ideal.Quotient.mk _ (psIn g m ![(1 : Fin 3), 2] ((anFB ty).G.F j) -
      MvPolynomial.C (MvPolynomial.constantCoeff (psIn g m ![(1 : Fin 3), 2] ((anFB ty).G.F j)))) :
      Jet ℂ (Fin 3 × Fin g) m) =
      jetN m (fun w => ((LinearMap.proj 1 : (Fin 3 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) +
        (LinearMap.proj 2 : (Fin 3 → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ))) w j) := by
    intro j
    simp only [LinearMap.proj_apply, LinearMap.add_apply, Pi.add_apply]
    rw [show (anFB ty).G.F j = addF ℂ g j from rfl, psIn_add, jetN_coord_add]
    rfl
  have h1 := jetRd_pe_two Φ e he m (fun j => MvPolynomial.X ((0 : Fin 3), j))
    (fun j => psIn g m ![1, 2] ((anFB ty).G.F j)) (LinearMap.proj 0) (LinearMap.proj 1 + LinearMap.proj 2) (hX 0) hF
  have h2 := jetRd_pe_two Φ e he m (fun j => MvPolynomial.X ((0 : Fin 3), j))
    (fun j => MvPolynomial.X ((1 : Fin 3), j)) (LinearMap.proj 0) (LinearMap.proj 1) (hX 0) (hX 1)
  have h3 := jetRd_pe_two Φ e he m (fun j => MvPolynomial.X ((0 : Fin 3), j))
    (fun j => MvPolynomial.X ((2 : Fin 3), j)) (LinearMap.proj 0) (LinearMap.proj 2) (hX 0) (hX 2)
  have h2' := (jetRd_mul_inv_pow _ _ _ _ g Φ.toAnFr 3 m _ _ _ _ _ _ _ _ _ _ h2 h2).2.1
  have h3' := (jetRd_mul_inv_pow _ _ _ _ g Φ.toAnFr 3 m _ _ _ _ _ _ _ _ _ _ h3 h3).2.1
  have h23 := (jetRd_mul_inv_pow _ _ _ _ g Φ.toAnFr 3 m _ _ _ _ _ _ _ _ _ _ h2' h3').1
  have hR := (jetRd_mul_inv_pow _ _ _ _ g Φ.toAnFr 3 m _ _ _ _ _ _ _ _ _ _ h1 h23).1
  have hS := sameSum_of_jetMap Φ.toAnFr hL.1 hR.1 (count (LinearMap.proj 0) (LinearMap.proj 1) (LinearMap.proj 2))
  have hC := GlobalTheory.AnVal.JetCorr.corr_of_jetRd _ _ _ _ g Φ.toAnFr himm 3 m _ _ _ _ _ _ _ _ _ _ hL hR hS
  exact hC
end GlobalTheory.AnValSecondLaw
