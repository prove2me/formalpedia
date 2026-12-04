-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.lc_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:29:12.362582+00:00
-- url     : https://prove2.me/submissions/ff79a75d-523b-4a16-813a-bcd13e01fece

import Definitions.hex_18.hex_db.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOfCore
import Definitions.hex_18.hex_48.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_CoreTop
import Definitions.hex_39.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOf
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw
theorem solution (h : FFT) : LC := by
  exact LC.lc_of_core (P2M_PositivityTheory_Rg_Sw_LC_Core_coreLC_of__479d7b69ca08 LC.bicomm (LC.equivLift_of h LC.semiFam LC.dens LC.symKComm LC.invOp LC.formFacts) LC.repB LC.formFacts)
