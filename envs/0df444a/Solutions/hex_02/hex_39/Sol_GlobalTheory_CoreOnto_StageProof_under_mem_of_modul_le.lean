-- Prove2me | solution 1 for GlobalTheory.CoreOnto.StageProof.under_mem_of_modul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:41:13.909675+00:00
-- url     : https://prove2.me/submissions/322773eb-f2be-4234-8b14-087f5b820134

import Definitions.hex_1a.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsCoreLat
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_aa.hex_82.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_EisRegularAtOfEisPoleLE
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_96.hex_4e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelWeilUnitaryConvergent_6cdf70ad939a5ece
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_9d.hex_eb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqExistsIffDsExists_9f0bd1a8d54ec461
import Definitions.hex_4d.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarisationTwistLatticeSelfDualSameStabilisersStatement
import Definitions.hex_75.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CongruenceSubgroupLevelMemberClausesStatement
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeChangeOfLatticeLawsStatement
import Definitions.hex_2b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WittIdxOfParallelSig
import Definitions.hex_65.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TestGridStageLatticesPropertiesProof
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0f.hex_a5.Thm_GlobalTheory_IdemSupport_eq_of_le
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows GlobalTheory.CoreOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct nonZeroDivisors ComplexConjugate
open GlobalTheory GlobalTheory.CoreOnto GlobalTheory.CoreOnto.StageProof
namespace GlobalTheory.CoreOnto.StageProof
theorem _root_.solution {D : D7} {T : Type} {L : LevCh D T} (P : GlobalTheory.ChiGrid.Places L) (sc : Consts)
    (Q : HeightOneSpectrum (𝓞 D.host.E)) (h : P.modul sc ≤ Q.asIdeal) : Q.under (𝓞 D.host.F) ∈ P.S0 := by
  unfold GlobalTheory.ChiGrid.Places.modul at h
  obtain ⟨v, hv, hle⟩ := (Ideal.IsPrime.prod_le Q.isPrime).1 h
  have hd : 0 < P.depth sc v ∨ P.depth sc v = 0 := by omega
  rcases hd with hd | hd
  · have h1 : (P.w v).asIdeal ≤ Q.asIdeal := Q.isPrime.le_of_pow_le hle
    have h2 : (P.w v).asIdeal = Q.asIdeal := (P.w v).isMaximal.eq_of_le Q.isPrime.ne_top h1
    have h3 : P.w v = Q := HeightOneSpectrum.ext h2
    rw [← h3, P.w_over v hv]
    exact hv
  · rw [hd, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
    exact absurd hle Q.isPrime.ne_top
end GlobalTheory.CoreOnto.StageProof
