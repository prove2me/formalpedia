-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.PW.Top.discharge_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T04:37:30.415682+00:00
-- url     : https://prove2.me/submissions/2a09f839-d7e3-4585-8101-68341877181c

import Definitions.hex_06.hex_f2.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalP
import Definitions.hex_99.hex_b4.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_WeylInt
import Definitions.hex_d3.hex_b4.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_ZpClosedToAddSubgroup
import Definitions.hex_de.hex_3f.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_SchurTraceProofs_CompEqZeroOfNotDle
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Theorems.hex_32.hex_3e.Thm_Formalism_InvariantFactorPaths_PW_Top_dischargeW
import Theorems.hex_2f.hex_cd.Thm_Formalism_InvariantFactorPaths_PW_Top_dischargeE
import Theorems.hex_f6.hex_b3.Thm_Formalism_InvariantFactorPaths_PW_comm_projection_holds
import Theorems.hex_ad.hex_18.Thm_Formalism_InvariantFactorPaths_PW_dischargeP_of
import Theorems.hex_85.hex_58.Thm_Formalism_InvariantFactorPaths_PW_discharge_of_pwe
import Theorems.hex_6c.hex_3a.Thm_Formalism_InvariantFactorPaths_PW_homInv_of
import Theorems.hex_b9.hex_69.Thm_Formalism_InvariantFactorPaths_PW_intP_of
import Theorems.hex_f1.hex_e0.Thm_Formalism_InvariantFactorPaths_PW_invariant_inverse_holds
import Theorems.hex_8b.hex_d1.Thm_Formalism_InvariantFactorPaths_PW_invariant_natural_holds
import Theorems.hex_d9.hex_f8.Thm_Formalism_InvariantFactorPaths_PW_lattice_basis_polynomial
import Theorems.hex_6e.hex_4c.Thm_Formalism_InvariantFactorPaths_PW_projection_lattice_holds
import Theorems.hex_28.hex_b8.Thm_Formalism_InvariantFactorPaths_PW_schurTrace_of
import Theorems.hex_e2.hex_2e.Thm_Formalism_InvariantFactorPaths_PW_typeInt_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Formalism.InvariantFactorPaths.PW.Top
private theorem intP_statement : IntP := by
  have hInv : InvInv := invariant_inverse_holds
  exact intP_of (typeInt_of invariant_natural_holds (homInv_of hInv) (schurTrace_of hInv)) lattice_basis_polynomial
end Formalism.InvariantFactorPaths.PW.Top
end

set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.PW.Top
namespace Formalism.InvariantFactorPaths.PW.Top
theorem _root_.solution : HeightBoundImplication :=
  discharge_of_pwe (dischargeP_of projection_lattice_holds comm_projection_holds intP_statement) dischargeW dischargeE
end Formalism.InvariantFactorPaths.PW.Top
