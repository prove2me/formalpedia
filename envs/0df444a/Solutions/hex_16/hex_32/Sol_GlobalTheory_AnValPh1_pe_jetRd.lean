-- Prove2me | solution 1 for GlobalTheory.AnValPh1.pe_jetRd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:05:16.400662+00:00
-- url     : https://prove2.me/submissions/6257d4a3-3e35-48c0-8828-a07be89ffca8

import Mathlib
import Definitions.hex_86.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ThConst
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_7d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CubicalReadingOneAnalyticFrameStatement
import Definitions.hex_63.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsHolFamPullbackLiftOfCommonBase
import Definitions.hex_fd.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetRdMulInvPow
import Definitions.hex_4b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CorrOfJetsOfAnalyticFrameProductsStatement
import Definitions.hex_97.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AppLESpMapJetPt
import Definitions.hex_9e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CmFrameJetPointsAreExponentialJets
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_JetReadingLinearSubstitutionPoints
import Definitions.hex_b6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_AnalyticFrameFirstPartialLawTrivial
import Theorems.hex_2b.hex_d5.Thm_GlobalTheory_AnValPh1_psumL_apply
import Theorems.hex_11.hex_82.Thm_GlobalTheory_AnValPh1_jetN_psum
import Theorems.hex_de.hex_87.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_mk_trunc_coe
import Theorems.hex_5e.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdJet_psTrunc_eq
import Theorems.hex_5f.hex_1b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetMap_mk
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_CubeReading_psumL_apply
import Theorems.hex_3e.hex_31.Thm_GlobalTheory_JetLinSub_jetRd_linSubst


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
open GlobalTheory GlobalTheory.AnValPh1
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.AnVal
open scoped ContDiff
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} [Algebra c.F ℂ] {y : FrPt Xo c ℂ} {g : ℕ} {ty : Fin g → (E →+* ℂ)}
  {el : Fin g ≃ Lt1 Dw} (Φ : AnPt y g ty el)
namespace GlobalTheory.AnValPh1
theorem _root_.solution (e : ∀ m, FrTy y g Φ.jx m) (he : Φ.IsAnE e) (m : ℕ) {n : ℕ} (T : Fin 2 → Finset (Fin n))
    (hT : Disjoint (T 0) (T 1)) (φ : Fin 2 → Fin g → MvPolynomial (Fin n × Fin g) ℂ)
    (hφ : ∀ k j, Ideal.Quotient.mk (orig ℂ (Fin n × Fin g) ^ (m + 1))
      (φ k j - MvPolynomial.C (MvPolynomial.constantCoeff (φ k j))) =
      Ideal.Quotient.mk _ (∑ i ∈ T k, MvPolynomial.X (i, j))) :
    Φ.toAnFr.JetRd m _ _ (pe y g Φ.jx e m φ) (fun K => psumL n g ⟨K.down.biUnion T⟩) := by
  let B : (Fin n → Fin g → ℂ) →ₗ[ℂ] (Fin 2 → Fin g → ℂ) := LinearMap.pi fun k => psumL n g ⟨T k⟩
  have h := GlobalTheory.JetLinSub.jetRd_linSubst _ _ _ _ g Φ.toAnFr 2 n m B (fun p : Fin 2 × Fin g => φ p.1 p.2) (fun p => by
    rw [← MvPolynomial.coe_X, psJet, FBIdJet.psTrunc_eq, FBIdJet.mk_trunc_coe, jetSubstP, GermD.jetMap_mk,
      MvPolynomial.aeval_X, hφ]
    exact (jetN_psum m (T p.1) p.2).symm) _ _ _ _ _ (he m).2
  have hΛ : (fun K => psumL 2 g K ∘ₗ B) = fun K => psumL n g ⟨K.down.biUnion T⟩ := by
    funext K
    obtain ⟨K⟩ := K
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.comp_apply, psumL_apply, psumL_apply, Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun k _ => psumL_apply n g (T k) w
    · intro a _ b _ hab
      fin_cases a <;> fin_cases b
      · exact absurd rfl hab
      · exact hT
      · exact hT.symm
      · exact absurd rfl hab
  rw [hΛ] at h
  exact h
end GlobalTheory.AnValPh1
