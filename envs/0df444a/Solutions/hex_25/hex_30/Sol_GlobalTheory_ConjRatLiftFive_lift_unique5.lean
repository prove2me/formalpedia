-- Prove2me | solution 1 for GlobalTheory.ConjRatLiftFive.lift_unique5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T08:48:18.28097+00:00
-- url     : https://prove2.me/submissions/42591950-5b92-45a5-8d7c-be39943a372e

import Mathlib
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_02.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalLiftOfOneMap
import Definitions.hex_bb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JEvExistsAndJEvBar
import Definitions.hex_9e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EvInjOfIsModelsOfTie
import Definitions.hex_09.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefMapNormEquivariantBasisOfFive
import Definitions.hex_95.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIoConjOfFive
import Definitions.hex_c1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharactersEmbeddingsOfCharacterisationStatement
import Definitions.hex_e6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftOfCharacterisationClausesStatement
import Definitions.hex_60.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLiftUniqueAndBaseDatumStatement
import Definitions.hex_a6.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralShiftPhaseConjReadingsFiveClausesStatement
import Definitions.hex_2b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatesOfRationalThetaLiftFromCharacterisatio
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3a.hex_1b.Thm_GlobalTheory_ConjCharUnique_conjChar_unique_ofFive
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_70.hex_65.Thm_GlobalTheory_GalLift_isConjLift_iff
import Theorems.hex_64.hex_85.Thm_GlobalTheory_GalLift_overK_iff_good_ofFive
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_0c.hex_d4.Thm_GlobalTheory_T_conjugateLift_unique_and_baseDatum
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR
open Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne GlobalTheory.GalLift.Assembly
open GlobalTheory GlobalTheory.ConjRatLiftFive
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {F : Face D A}
  {κw : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.ConjRatLiftFive
theorem _root_.solution (hR : GlobalTheory.Core5 R F) (fw : FWTie T R κw v₀) (hI : EvInj T R v₀) (i : Fin D.R.m) {gramR c0R c0L}
    (hT : Comparison₂ R gramR c0R c0L) {σ : D.what₂.LL →+* ℂ} (hσ : OverK σ) {μ' η' c c₁ H j th μ'' η'' c' c₁' H' j' th'}
    (h : IsConjDatum R i σ (c0L i) μ' η' c c₁ H j th) (h' : IsConjDatum R i σ (c0L i) μ'' η'' c' c₁' H' j' th') :
    ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ x, th' (j' x) = κ • th (j x) := by
  have e1 : μ'' = μ' := (GlobalTheory.ConjCharUnique.conjChar_unique_ofFive R F hR i σ).1 _ _ h'.1 h.1
  have e2 : η'' = η' := (GlobalTheory.ConjCharUnique.conjChar_unique_ofFive R F hR i σ).2 _ _ h'.2.1 h.2.1
  subst e1 e2
  have h1 := (isConjLift_iff R i σ _ _ _ _ _).1 h.2.2.2
  obtain ⟨ω, f₀, f, B, io, thP, hL, hp⟩ := h1
  have h2 := (isConjLift_iff R i σ _ _ _ _ _).1 h'.2.2.2
  obtain ⟨ω', f₀', f', B', io', thP', hL', hp'⟩ := h2
  have h3 := (GlobalTheory.T.conjugateLift_unique_and_baseDatum).1 R F hR i gramR c0R c0L hT σ hσ _ _ c c₁ H j c' c₁' H' j' h.2.2.1 h'.2.2.1 ω f₀ f B io thP
    ω' f₀' f' B' io' thP' hL hL'
  obtain ⟨κ, hκ, he⟩ := h3
  have hg : GoodEmb T.Q.c (res T σ) := (GlobalTheory.GalLift.overK_iff_good_ofFive T R F κw v₀ hR fw i σ).1 hσ
  let v : ∀ ρ, lowT (R.MW i σ) ρ := fun ρ => ⟨v₀ i σ ρ, ((fw.hv₀ i σ).1 ρ).2.1⟩
  let ev : (R.HW i σ).H →ₗ[ℂ] (GA D (Wc D i) → ℂ) := evL (R.HW i σ).e (v₀ i σ)
  have hev : Function.Injective ev := hI i σ hg
  refine ⟨κ, hκ, fun x => hev (Eq.trans ?_ (ev.map_smul _ _).symm)⟩
  exact (hp' (j' x) v).trans ((congrArg (R.eWf i σ) (he x _)).trans
    (((R.eWf i σ).map_smul _ _).trans (congrArg (κ • ·) (hp (j x) v).symm)))
end GlobalTheory.ConjRatLiftFive
