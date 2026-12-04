-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocMM.selfDual_fourfold_curveIdeal_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:20:05.27249+00:00
-- url     : https://prove2.me/submissions/e0d1079b-3218-484b-b5ef-cd9a009e8c3a

import Mathlib
import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_3b.hex_91.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaZJetsThree
import Definitions.hex_85.hex_cc.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementIota
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_1e.hex_b5.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
import Definitions.hex_92.hex_11.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaNormAtSplitPrimesStatement
import Definitions.hex_c9.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KappaOnNonsplitPrimesStatement
import Definitions.hex_6d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveIdealBaseThetaVectorNormalisedEveryPlace
import Theorems.hex_75.hex_d5.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_reix_isom
import Theorems.hex_c8.hex_81.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_reix_pow
import Theorems.hex_c3.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_selfDual_img
import Theorems.hex_82.hex_a2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_base_linkage_nonempty
import Theorems.hex_1e.hex_23.Thm_Formalism_L2_Ker_Base_areaOK
import Theorems.hex_fb.hex_fc.Thm_Formalism_L2_Ker_Base_lat0OK
import Theorems.hex_5c.hex_04.Thm_Formalism_L2_Ker_Base_latAll
import Theorems.hex_6f.hex_57.Thm_Formalism_L2_Th1_H_Cay_selfDual_img
import Theorems.hex_0c.hex_ae.Thm_Formalism_L2_Th1_H_CmData_selfDual_img
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4
import Theorems.hex_43.hex_1e.Thm_Formalism_MainNotions_GlobalTheoryTheory_Inhab_Adm_std
import Theorems.hex_4c.hex_b2.Thm_GlobalTheory_FourthRootStd_Adm_std
import Theorems.hex_56.hex_47.Thm_GlobalTheory_FourthRootStd_areaOK
import Theorems.hex_d9.hex_e6.Thm_GlobalTheory_FourthRootStd_lat0OK
import Theorems.hex_46.hex_95.Thm_GlobalTheory_FourthRootStd_reix_isom
import Theorems.hex_69.hex_29.Thm_GlobalTheory_FourthRootStd_reix_pow
import Theorems.hex_4c.hex_eb.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_selfDual_img


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Classical
open Formalism.L2.Th1.H
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
open Formalism.L2.Th1.GD (LocNorm InMul frameM thetaLin)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocMM
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ)
namespace GlobalTheory.ThLoc.LocMM
theorem _root_.solution (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    IsSelfDual (matH (blk4 (hOne B.L D.what₂.Tau))) (pow4 B.lamM) := by
  have h := ((B.latAll hcc hδ (base_linkage_nonempty D cc δ B)).1 2 2 _ _
    (Formalism.MainNotions.GlobalTheoryTheory.Inhab.Adm_std D 2 2 even_two even_two)).1
  rw [show TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ) = _ from B.areaOK, show TaylorLogMetric.La D B.tor _ _ = _ from B.lat0OK 2 2] at h
  have h2 := SO.selfDual_img _ _ (SO.reix D.what₂.Tau) (SO.reix_isom B.L D.what₂.Tau) _ h
  rw [SO.reix_pow] at h2
  exact h2
end GlobalTheory.ThLoc.LocMM
