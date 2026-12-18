-- Prove2me | solution 1 for GlobalTheory.HeightCounting.ThetaSt.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:26:05.910005+00:00
-- url     : https://prove2.me/submissions/523d356b-ac0e-48d1-aa16-f16b9e1dc636

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_e3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelCharacterEqProdSuperdiagonalSum
import Theorems.hex_a4.hex_8d.Thm_GlobalTheory_HeightCounting_ThetaSt_exists_theta
import Theorems.hex_2f.hex_c5.Thm_GlobalTheory_HeightCounting_ThetaSt_roots_g
import Theorems.hex_6e.hex_b4.Thm_Formalism_CountingSumsFrames_GlX_exists_theta
import Theorems.hex_91.hex_4a.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_exists_theta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_16.hex_74.Thm_Formalism_FourierDecayAlt_P_S6x3_exists_theta
import Theorems.hex_1a.hex_bd.Thm_Formalism_FourierDecayAlt_P_S6x4_exists_theta
import Theorems.hex_73.hex_79.Thm_Formalism_L2_Col_exists_theta
import Theorems.hex_db.hex_b2.Thm_Formalism_MainNotions_DIV_Ev_of_all
import Theorems.hex_7c.hex_c5.Thm_Formalism_MainNotions_LocalModelPeriodLattices_exists_theta
import Theorems.hex_f0.hex_a4.Thm_Formalism_MainNotions_Pk_EvD_of_all
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e5.hex_29.Thm_GlobalTheory_BoxTheta_exists_theta
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_DescentPairing_exists_theta
import Theorems.hex_9e.hex_39.Thm_GlobalTheory_Ex_CoordSeries_exists_theta
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_Ex_StepInh_exists_theta
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_11.hex_15.Thm_GlobalTheory_HeisenbergGaussianSeries_exists_theta
import Theorems.hex_8e.hex_0d.Thm_GlobalTheory_KerPow_exists_theta
import Theorems.hex_96.hex_2d.Thm_GlobalTheory_Mem_Top_Bl_StepW_of_all
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_of_all
import Theorems.hex_7f.hex_e1.Thm_GlobalTheory_ShFam_SrcFam_pins
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_55.hex_fe.Thm_GlobalTheory_ThetaInValues_exists_theta
import Theorems.hex_5e.hex_89.Thm_GlobalTheory_ThetaIntegral_exists_theta
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_ThetaLarge_exists_theta
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaScalar_exists_theta
import Theorems.hex_25.hex_33.Thm_GlobalTheory_ThetaUnit_exists_theta
import Theorems.hex_b3.hex_80.Thm_GlobalTheory_TorsionTheta_exists_theta
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_WeilCube_exists_theta
import Theorems.hex_33.hex_b8.Thm_GlobalTheory_WeilDown_exists_theta
import Theorems.hex_95.hex_28.Thm_GlobalTheory_ZH_ThetaData_exists_theta
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_4b.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_theta
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.RecTie Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.RatSide
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.ThetaSt
namespace GlobalTheory.HeightCounting.ThetaSt
theorem _root_.solution : ∀ hL : GlobalTheory.Published.LocalLanglandsGL, StepW Start fun K B f T w => ∀ (P : Pre2 K w) (x : St P), LA hL x → ∃ θ : ∀ kk : Fin 2, Multiplicative (ZMod ((Dof x).host.g kk)) →* (↥(Dof x).LL0)ˣ, (∀ kk, θ kk ≠ 1) ∧ LvlPsi x.m.z.R x.m.z.F x.m.z.cG θ := by
  intro hL
  refine StepW.of_all fun K B f T w _ _ _ P x _ => ?_
  have hζ := fun k => roots_g x k
  choose ζ hζ using hζ
  obtain ⟨θ, hne, hlvl, hpsi⟩ := exists_theta x.m.z.pins.keep.psi ζ hζ
  exact ⟨θ, hne, hlvl, hpsi⟩
end GlobalTheory.HeightCounting.ThetaSt
