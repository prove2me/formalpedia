-- Prove2me | solution 1 for GlobalTheory.CoverNef.nefFib_of_norms_adl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:13.886047+00:00
-- url     : https://prove2.me/submissions/2b688263-f62e-440c-bc65-252e5c6e158f

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModel
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_ae.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPowerStatement
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNormsStatement
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIffStatement
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullbackStatement
import Definitions.hex_24.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullbackStatement
import Definitions.hex_54.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfInducedOfInduced
import Definitions.hex_e4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifference
import Definitions.hex_3a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsPullbackPowerStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLogStatement
import Definitions.hex_3f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsScaleByConstantStatement
import Definitions.hex_00.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPower
import Theorems.hex_7e.hex_e5.Thm_GlobalTheory_CoverNef_nefFib_of_norms
import Theorems.hex_63.hex_a0.Thm_GlobalTheory_CoverNef_surjective_of_cover
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_c4.hex_6a.Thm_GlobalTheory_Mean4O_CoverDom_exists_cover_dominating
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_73.hex_4b.Thm_GlobalTheory_T_cover_norms_pullback_power
import Theorems.hex_b3.hex_70.Thm_GlobalTheory_T_nefFib_of_surjective_pullback
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_T_nefFib_pullback
import Theorems.hex_65.hex_24.Thm_GlobalTheory_T_norms_pullback_along_cover
import Theorems.hex_7f.hex_f5.Thm_GlobalTheory_T_norms_tensor_power
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_c0.hex_4c.Thm_P2M_GlobalTheory_T_nefFib_pow_iff__f59ab9eb0dd4
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverNef
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.CoverNef
theorem _root_.solution : Hypotheses2 → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (A : Adl (cxSt F) Y), A.NefFib →
    ∀ (V : Cover Y) (L : HermLB V.p) (k : ℕ), 0 < k → Norms V L (fun x => genAt A.D x ^ k) (fun σ y => k * lnAdl A σ y)
      (fun v e y => k * A.lg v e y) → NefFib L := by
  intro _ F _ _ Y A ⟨M, L₀, k₀, cf, hI, hN⟩ V L k hk hL
  obtain ⟨V', a, g, b, ha, hb, hj, hπ, hg, hb'⟩ := GlobalTheory.Mean4O.CoverDom.exists_cover_dominating F Y V M
  have N₁ := GlobalTheory.T.norms_tensor_power F Y V' _ _ _ _ (k₀ : ℕ) (GlobalTheory.T.norms_pullback_along_cover F Y V V' a ha g hj hπ hg L _ _ _ hL)
  have N₂ := GlobalTheory.T.norms_tensor_power F Y V' _ _ _ _ k (GlobalTheory.T.cover_norms_pullback_power F (cxSt F) Y A M L₀ k₀ cf hI V' b hb hb')
  have hc : (Function.support fun v => (k : ℝ) * (k₀ : ℕ) * (A.n : ℕ) * cf v).Finite :=
    hI.1.subset (Function.support_mul_subset_right _ _)
  have hP := nefFib_of_norms hc N₁ (N₂.congr (fun x => by rw [← pow_mul, ← pow_mul, mul_comm])
    (fun σ y => by ring) (fun v e y => by ring))
    ((GlobalTheory.T.nefFib_pow_iff' (𝓞 F) V'.X V'.p V'.ar.isProjOver _ k hk).2
      (GlobalTheory.T.nefFib_pullback (𝓞 F) M.X V'.X M.p V'.p M.ar.isProjOver V'.ar.isProjOver b hb L₀ hN))
  exact GlobalTheory.T.nefFib_of_surjective_pullback (𝓞 F) V.X V'.X V.p V'.p V.ar.isProjOver V'.ar.isProjOver a ha
    (surjective_of_cover a ha g hj hπ hg) L ((GlobalTheory.T.nefFib_pow_iff' (𝓞 F) V'.X V'.p V'.ar.isProjOver _ _ k₀.pos).1 hP)
end GlobalTheory.CoverNef
