-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Lev6.vol_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:56:33.26621+00:00
-- url     : https://prove2.me/submissions/c7b207a7-0b27-4a90-be60-79ec5ebd0c15

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_62.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsCompactSub
import Theorems.hex_e6.hex_fd.Thm_PositivityTheory_Rg_BcB_F_Lev6_hcs_ind
import Theorems.hex_ee.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x5_relIndex_ne_zero
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_0d.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx2_idx_eq
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CompanionTheory_IwLevels_relIndex_ne_zero
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_76.hex_b2.Thm_GlobalTheory_TrueChars_idx_eq
import Theorems.hex_c5.hex_53.Thm_GlobalTheory_UnitLemma_StabIndex_relIndex_ne_zero
import Theorems.hex_c4.hex_3e.Thm_PositivityTheory_Rg_BcB_F_FinConv_isCompact_maximal_pair
import Theorems.hex_17.hex_01.Thm_PositivityTheory_Rg_BcB_F_FinConv_isOpen_maximal_pair
import Theorems.hex_70.hex_be.Thm_PositivityTheory_Rg_BcB_F_Hint_idx_eq
import Theorems.hex_6a.hex_21.Thm_PositivityTheory_Rg_BcB_F_Hint_ind_mul
import Theorems.hex_5d.hex_0b.Thm_PositivityTheory_Rg_BcB_F_Hint_int_cosets
import Theorems.hex_84.hex_b2.Thm_PositivityTheory_Rg_BcB_F_Hint_relIndex_ne_zero
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Lev6
open FinConv
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} {S : Set (Pl E)}
variable (hmul : ∀ (i : Slot S) (x y : Gf E a b), i.cp a b (x * y) = i.cp a b x * i.cp a b y)
namespace PositivityTheory.Rg.BcB.F.Lev6
theorem _root_.solution (ν : Measure (Gf E a b)) [ν.IsHaarMeasure] (V : Subgroup (Gf E a b)) (hVo : IsOpen (V : Set (Gf E a b)))
    (hVc : IsCompact (V : Set (Gf E a b))) (hVK : V ≤ (Kf E a).prod (Kf E b)) :
    (ν.real (((Kf E a).prod (Kf E b) : Subgroup (Gf E a b)) : Set (Gf E a b)) : ℂ) =
      (ν.real (V : Set (Gf E a b)) : ℂ) * ((V.relIndex ((Kf E a).prod (Kf E b)) : ℕ) : ℂ) := by
  have : BorelSpace (Gf E a b) := ⟨rfl⟩
  have hidx : V.relIndex ((Kf E a).prod (Kf E b)) ≠ 0 := Hint.relIndex_ne_zero hVo isCompact_maximal_pair
  have hI := Hint.int_cosets ν V hVo hVc.measure_lt_top.ne
    ((((Kf E a).prod (Kf E b) : Subgroup (Gf E a b)) : Set (Gf E a b)).indicator 1)
    (hcs_ind ((((Kf E a).prod (Kf E b)) : Subgroup (Gf E a b)).isClosed_of_isOpen isOpen_maximal_pair) isCompact_maximal_pair le_rfl)
    (fun v hv x => Hint.ind_mul _ (hVK hv) x)
  rw [Hint.idx_eq _ V hVK hidx] at hI
  rw [← hI]
  have e : ((((Kf E a).prod (Kf E b) : Subgroup (Gf E a b)) : Set (Gf E a b)).indicator (1 : Gf E a b → ℂ)) =
      (((Kf E a).prod (Kf E b) : Subgroup (Gf E a b)) : Set (Gf E a b)).indicator (fun _ => (1 : ℂ)) := rfl
  rw [e, integral_indicator_const _ isOpen_maximal_pair.measurableSet, Complex.real_smul, mul_one]
end PositivityTheory.Rg.BcB.F.Lev6
