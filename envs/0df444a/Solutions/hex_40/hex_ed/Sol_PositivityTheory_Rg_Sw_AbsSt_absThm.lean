-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.absThm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:29:19.618792+00:00
-- url     : https://prove2.me/submissions/39db6ef6-6b8a-4c23-a351-fb2cba5d61c2

import Definitions.hex_2f.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenCoreTop
import Definitions.hex_57.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TwoSided
import Definitions.hex_63.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_NullIff
import Definitions.hex_39.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOf
import Definitions.hex_37.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacuumGeneratesPolynomials
import Theorems.hex_b4.hex_2a.Thm_PositivityTheory_Rg_Sw_LC_lc_of_core
import Theorems.hex_ee.hex_1f.Thm_PositivityTheory_Rg_Sw_LC_bicomm
import Theorems.hex_53.hex_1b.Thm_PositivityTheory_Rg_Sw_LC_equivLift_of
import Theorems.hex_ae.hex_3a.Thm_PositivityTheory_Rg_Sw_LC_semiFam
import Theorems.hex_c0.hex_63.Thm_PositivityTheory_Rg_Sw_LC_dens
import Theorems.hex_31.hex_25.Thm_PositivityTheory_Rg_Sw_LC_symKComm
import Theorems.hex_be.hex_fe.Thm_PositivityTheory_Rg_Sw_LC_invOp
import Theorems.hex_bc.hex_11.Thm_PositivityTheory_Rg_Sw_LC_formFacts
import Theorems.hex_82.hex_ec.Thm_PositivityTheory_Rg_Sw_LC_repB
import Theorems.hex_16.hex_4c.Thm_P2M_PositivityTheory_Rg_Sw_LC_Core_coreLC_of__479d7b69ca08
import Theorems.hex_74.hex_e2.Thm_PositivityTheory_Rg_Sw_AbsSt_absThm_of
import Theorems.hex_ef.hex_22.Thm_PositivityTheory_Rg_Sw_lv
import Theorems.hex_c3.hex_c5.Thm_PositivityTheory_Rg_Sw_cyc_of
import Theorems.hex_27.hex_a6.Thm_PositivityTheory_Rg_Sw_fft
import Theorems.hex_42.hex_4c.Thm_PositivityTheory_Rg_Sw_nullIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
theorem solution : AbsThm := by
  exact absThm_of lv (cyc_of fft) (LC.lc_of_core (P2M_PositivityTheory_Rg_Sw_LC_Core_coreLC_of__479d7b69ca08 LC.bicomm (LC.equivLift_of fft LC.semiFam LC.dens LC.symKComm LC.invOp LC.formFacts) LC.repB LC.formFacts)) nullIff
