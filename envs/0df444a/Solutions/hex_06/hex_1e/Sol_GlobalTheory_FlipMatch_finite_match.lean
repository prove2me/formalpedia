-- Prove2me | solution 1 for GlobalTheory.FlipMatch.finite_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:09.498393+00:00
-- url     : https://prove2.me/submissions/5452a99c-5ce3-4a6c-82c2-d04d6782d61f

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_e9.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNatDatumSquareFlip
import Definitions.hex_17.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrientedHermitianFormQuadSumEqTrace
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceData
import Definitions.hex_42.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFrameDatumZetaIntegralEqSmallerStatement
import Definitions.hex_99.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTripleOfSquareGridLatticeCompatibleStatement
import Definitions.hex_c9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareModelNegSpaceGoodSchroedingerStatement
import Definitions.hex_a9.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilRepSquarePairCharactersAlphaQuotientStatement
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPartialFourierColumnBlockSchwartzBruhatStatement
import Definitions.hex_37.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PartialFourierSumInverseOfLatticeDepthStatement
import Definitions.hex_50.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityTransportLocalFieldIsoStatement
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChangesStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorSymplecticFormAtSplitFinitePlaceStatement
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergOperatorIsotropicTranslationCharSplitStatement
import Definitions.hex_a3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPlaceIsoReadingComponentsCharactersStatement
import Definitions.hex_c4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMixedLagrangianChartIntegralRowChangeStatement
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MixedLagrangianOppositeLagrangianChartStatement
import Definitions.hex_2f.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGaussianVacuumProductUnitVacuaStatement
import Definitions.hex_c3.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitVacuaProductEqGaussianDatumSmallModelStatement
import Definitions.hex_04.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDatumLocalFunctionsEqPureTensorScalarStatement
import Definitions.hex_f8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarFiniteTensorEqDatumSmallModelStatement
import Definitions.hex_0e.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemSBOfIsNatDatum
import Theorems.hex_42.hex_6a.Thm_GlobalTheory_FlipMatch_isGauss_smul
import Theorems.hex_6d.hex_90.Thm_GlobalTheory_FlipMatch_mem_SB_of_isNatDatum
import Theorems.hex_e0.hex_1d.Thm_GlobalTheory_FlipMatch_local_match
import Theorems.hex_7c.hex_42.Thm_GlobalTheory_FlipMatch_exists_finPart
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_3e.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_hst
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_b0.hex_5d.Thm_GlobalTheory_FunObj_Good_under_injOn
import Theorems.hex_ad.hex_ea.Thm_GlobalTheory_FunObj_LocTensor_isNatDatum_flipAt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b3.hex_83.Thm_GlobalTheory_LevelOpen_exists_finPart
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9f.hex_d5.Thm_GlobalTheory_T_exists_gaussianVacuum_product_unitVacua
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_T_exists_scalar_finiteTensor_eq_datum_smallModel
import Theorems.hex_89.hex_03.Thm_GlobalTheory_T_finiteDatum_localFunctions_eq_pureTensor_scalar
import Theorems.hex_30.hex_d8.Thm_GlobalTheory_T_unitVacua_product_eq_gaussianDatum_smallModel
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_90.hex_37.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_Four_triple
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
noncomputable section
open GlobalTheory GlobalTheory.FlipMatch
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {μ₀ : T}
namespace GlobalTheory.FlipMatch
theorem _root_.solution (hL : L.Is μ₀) (W : G.Weil) (B : Frames G) (ρ : RealMatch W) (t : T) (i j : Fin D.R.m) (M : Vol G)
    (hst : SquareStanding G t) {e : Num G i j} {Bs : Base D.host.F D.host.E} {Γ : GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation.Geo G i j}
    {X : Chars D.host.F D.host.E} {om : Rep D.sp.cm.sig Γ.V Γ.W} {om' : Rep D.sp.cm.sig Γ.V' Γ.W}
    (h : IsTripleOf W M t i j e Bs Γ X) {R Rf} (hm : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched Bs Γ X om om' R Rf)
    (hti : IsDoublyCompatible t i j e Bs Γ X) :
    ∃ f₀ f₀', (f₀ ≠ 0 ∧ Γ.M.IsGauss Bs.ψ Bs.emb f₀) ∧ (f₀' ≠ 0 ∧ Γ.M'.IsGauss Bs.ψ Bs.emb f₀') ∧
      ∀ n Φ τ τ', (∀ w ∈ locPl G t, depthAt G w ≤ n w ∧ IsNatDatum (unifAt w) (n w) (Φ w)) → HasFlip B t ρ i j n Φ τ τ' →
        ∃ φ φ', IsFinPart Γ.M X.T φ ∧ IsFinPart Γ.M' X.T φ' ∧ IsDatumA W e Γ τ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀ φ) ∧
          IsDatumB W e Γ τ' (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f₀' φ') ∧ ∀ v, Rf.p v (φ v) = Rf.p' v (φ' v) := by
  have hT := hm.triple
  have H := fun (w : Pl D.host.E) (hw : w ∈ locPl G t) => local_match hL W B t i j M hst h hm hti.1 hw rfl
  choose! ι ι' h1 h2 h3 using H
  obtain ⟨f, f1, f2, f3⟩ := GlobalTheory.T.exists_gaussianVacuum_product_unitVacua hL W ρ t i j M hst e Bs Γ X om om' h hT hti.1
  obtain ⟨f', g1, g2, g3⟩ := GlobalTheory.T.unitVacua_product_eq_gaussianDatum_smallModel hL W ρ t i j M hst e Bs Γ X om om' h hT hti
  obtain ⟨s, hs, a⟩ := GlobalTheory.T.finiteDatum_localFunctions_eq_pureTensor_scalar hL W B ρ t i j M hst e Bs Γ X om om' h hT hti.1 f f3 ι h1
  obtain ⟨s', hs', b⟩ := GlobalTheory.T.exists_scalar_finiteTensor_eq_datum_smallModel hL W B ρ t i j M hst e Bs Γ X om om' h hT hti f' g3 ι' h2
  refine ⟨s • f, s' • f', ⟨smul_ne_zero hs f1, isGauss_smul f2 hs⟩, ⟨smul_ne_zero hs' g1, isGauss_smul g2 hs'⟩, ?_⟩
  rintro n Φ τ τ' hn ⟨ε, hε, c, d⟩
  have hf : ∀ w ∈ locPl G t, IsNatDatum (unifAt w) (n w) (flipAt W t i j w (n w) (Φ w)) := fun w hw =>
    LocTensor.isNatDatum_flipAt hL W i j hw (fun hmem => hst.2 w hw (by
      have e : ((D.host.QS * D.host.q * D.host.d * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) =
          (D.host.d : 𝓞 D.host.E) * ((D.host.QS * D.host.q * Ideal.absNorm D.host.ccK : ℕ) : 𝓞 D.host.E) := by push_cast; ring
      rw [e]; exact Ideal.mul_mem_left _ _ hmem)) (hn w hw).1 (hn w hw).2
  have hinj : ∀ w ∈ locPl G t, ∀ w' ∈ locPl G t, w.under (𝓞 D.host.F) = w'.under (𝓞 D.host.F) → w = w' :=
    fun w hw w' hw' e => Good.under_injOn hL G t hw hw' e
  obtain ⟨φ, p1, p2⟩ := exists_finPart hT.geo.hM hti.1.2.2.1 hinj (fun w φ => ι w φ = flipAt W t i j w (n w) (Φ w))
    fun w hw => (h1 w hw).1.2.2 (mem_SB_of_isNatDatum (hf w hw))
  obtain ⟨φ', q1, q2⟩ := exists_finPart hT.geo.hM' hti.1.2.2.1 hinj (fun w φ => ι' w φ = Φ w)
    fun w hw => (h2 w hw).1.2.2 (mem_SB_of_isNatDatum (hn w hw).2)
  refine ⟨φ, φ', p1, q1, a ε hε n _ τ hf d φ p1 p2, b ε hε n _ τ' (fun w hw => (hn w hw).2) c φ' q1 q2, fun v => ?_⟩
  by_cases hv : v ∈ X.T
  · obtain ⟨w, hw, rfl⟩ := (hti.1.2.2.1 v).1 hv
    exact h3 w hw _ _ (hn w hw).1 (hn w hw).2 _ (p1.1 _) _ (q1.1 _) (p2 w hw) (q2 w hw)
  · rw [p1.2 v hv, q1.2 v hv, (hm.fin.sph v hv).1]
end GlobalTheory.FlipMatch
