-- Prove2me | solution 1 for GlobalTheory.Mem.R3.RowHk.chi_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:33:57.037668+00:00
-- url     : https://prove2.me/submissions/ca9e327e-fda9-42ed-9afe-59ea81f00d79

import Mathlib
import Definitions.hex_c9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsDeco
import Definitions.hex_c2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NVNeZero
import Definitions.hex_9a.hex_6f.Def_Formalism_LocalToGlobal_Columns_MtHeckeSum
import Definitions.hex_cd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralEqZero
import Definitions.hex_05.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteAdelicUnitaryConjIntegralFrame
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceSupportLevelStandardCoordinates
import Definitions.hex_5a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftFormLevelSplitsAtOffLevelSplitPlace
import Definitions.hex_a2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftLevelTypeTrivialSplitPlaceSupport
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdentityIntegralUnitaryFrameCoordinatesOfUnitGra
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_40.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicPointFinitePartEqRealOneStatement
import Definitions.hex_92.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjUniformizerIsUniformizerConjPrimeStatement
import Definitions.hex_e2.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitIdempotentAtConjugatePrimeStatement
import Definitions.hex_b0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrimeIdempotentMulEqZeroOfVanishingAtPlaceStatement
import Definitions.hex_f5.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCompletedSelfDualLatticeIffIntegralStdFrameStatement
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameTransportEtaSupportedAtPlaceIdempotentStatement
import Definitions.hex_8e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeElementInvLatticeClausesOfFrameConjStatement
import Definitions.hex_e1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeElementUniformizerRatioDeterminantStatement
import Definitions.hex_00.hex_78.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitHeckeRowsEqDoubleCosetOperators
import Theorems.hex_35.hex_93.Thm_GlobalTheory_Mem_R3_RowHk_under_ne
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_9a.hex_ab.Thm_Formalism_L2_DIV_lev_le_parLev
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e3.hex_d9.Thm_GlobalTheory_GoodFiniteDim_levFn_eq_one
import Theorems.hex_0d.hex_0d.Thm_GlobalTheory_LevSplit_levFn_eq_one
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_c7.hex_bb.Thm_GlobalTheory_Mem_R3_LiftBrg_SplitLoc_isLocEnv_iff
import Theorems.hex_50.hex_9b.Thm_GlobalTheory_Mem_R3_LiftInertChi_redFn_eq_one_of_locAt
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_bd.hex_d5.Thm_GlobalTheory_ThetaIntegrand_levFn_eq_one
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3.LiftBrg GlobalTheory.Mem.R3.LiftBrg.SplitLoc
set_option maxHeartbeats 2000000
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.RowHk
variable {D : D7} (V : HSp D) (n : ℕ) [NeZero n] (h : n = V.rank)
variable (L' : LevDat D.host.E ℂ V.rank) (SG : Finset (Pl D.host.E)) (hsub : ∀ PP, PP ∈ L'.Pg ∨ PP ∈ L'.Q → PP ∈ SG)
  {Pl0 : Type} (pl : Pl0 → Pl D.host.E) (ok : Set Pl0) (x : ok × ℕ) (hoffP : pl x.1 ∈ Formalism.L2.DIV.offSet ∅ SG ∅)
include hsub hoffP
namespace GlobalTheory.Mem.R3.RowHk
theorem _root_.solution (β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)) (j : (levEnv V β L').J) (hj : isLocEnv V pl ok x j) :
    (levEnv V β L').χ j = 1 := by
  have e : (levEnv V β L').χ j = Formalism.L2.DIV.levFn β (flag1L L') (Formalism.UG.bc (swapAE D) (j : Bridge.Gf V).1) := rfl
  have hm : Formalism.UG.bc (swapAE D) (j : Bridge.Gf V).1 ∈ Formalism.L2.DIV.lev D.sp.cm V.gram β (flag1L L') := j.2
  have hSt := Formalism.L2.DIV.parLev_St (Formalism.L2.DIV.lev_le_parLev hm)
  have hloc := (isLocEnv_iff V pl ok x j hoffP.1).1 hj
  rw [e]
  exact GlobalTheory.LevSplit.levFn_eq_one _ _ _ fun PP hPP =>
    GlobalTheory.Mem.R3.LiftInertChi.redFn_eq_one_of_locAt _ _ hSt _ hloc PP (under_ne V L' SG hsub pl ok x hoffP PP hPP)
end GlobalTheory.Mem.R3.RowHk
