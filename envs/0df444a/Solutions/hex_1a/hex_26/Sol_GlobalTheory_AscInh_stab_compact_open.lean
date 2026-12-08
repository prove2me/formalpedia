-- Prove2me | solution 1 for GlobalTheory.AscInh.stab_compact_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:49:07.735306+00:00
-- url     : https://prove2.me/submissions/71fe345f-97f3-47f8-b123-cad231444b97

import Mathlib
import Definitions.hex_6c.hex_73.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TowerEx
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_5e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionMixedCoordsRankZero
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaHeisenbergConjugationNegHermitianSpace
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactParahoricLevelAndContainsLifts
import Definitions.hex_1e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowBesZeroE
import Definitions.hex_43.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumPowersUnramifiedEtaTilde
import Definitions.hex_1f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormCoprimeOfSup
import Definitions.hex_1a.hex_91.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExtendByZeroTrivialDecomposition
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_DefiniteQuotient_exists_compact
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_df.hex_fa.Thm_GlobalTheory_Ker_CongTop_exists_compact
import Theorems.hex_c5.hex_ad.Thm_GlobalTheory_Ker_CongTop_isClosed_GfC
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_8e.hex_98.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact
import Theorems.hex_3a.hex_07.Thm_GlobalTheory_ParahoricCompact_exists_compact
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_a4.hex_37.Thm_GlobalTheory_RootExch_CoefInt_exists_compact
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_12.hex_fa.Thm_GlobalTheory_ThetaIntegrand_eventually_princ
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AscInh
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.AscInh
theorem _root_.solution (W : HSp D) (β : GL (Fin W.rank) (Lev.EAf D)) :
    IsCompact (Lev.levA W (Formalism.L2.DIV.St β) : Set (GA D W)) ∧
      IsOpen (((Lev.levA W (Formalism.L2.DIV.St β)).subgroupOf (GfC W) : Subgroup (GfC W)) : Set (GfC W)) := by
  have := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA D.sp.cm.sig W.gram
  have ho : IsOpen (((Formalism.L2.DIV.St β).comap (Lev.finE W) : Subgroup (GA D W)) : Set (GA D W)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    filter_upwards [GlobalTheory.ThetaIntegrand.eventually_princ W β ∅] with κ hh
    exact hh.2.1
  obtain ⟨C, hC, hCm⟩ := GlobalTheory.ParahoricCompact.exists_compact W β
  refine ⟨hC.of_isClosed_subset ((GlobalTheory.Ker.CongTop.isClosed_GfC W).inter (Subgroup.isClosed_of_isOpen _ ho))
    fun k hk => hCm k hk.1 hk.2, ?_⟩
  convert ho.preimage (continuous_subtype_val (p := fun x => x ∈ GfC W)) using 1
  ext k
  exact ⟨fun hk => hk.2, fun hk => ⟨k.2, hk⟩⟩
end GlobalTheory.AscInh
