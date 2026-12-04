-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsES.ES_selfadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:44:52.278347+00:00
-- url     : https://prove2.me/submissions/ab09f588-e9ef-47cf-938f-b1790ae33b5e

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_4f.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsGA
import Definitions.hex_fe.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsES
import Theorems.hex_fd.hex_88.Thm_Formalism_L2_SG_Pf_AllRowsES_ES_idem
import Theorems.hex_05.hex_81.Thm_Formalism_L2_SG_Pf_AllRowsES_ES_central
import Theorems.hex_b1.hex_bb.Thm_Formalism_L2_SG_Pf_AllRowsGA_selfadj_of_central_idem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsES
open Formalism.BasicNotions Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA Formalism.L2.SG.Pf.AllRowsFin
  Formalism.L2.SG.Pf.AllRowsRhoX
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsES
theorem _root_.solution (S : Set (Tup2 D)) : conjA (ES S) = ES S :=
  selfadj_of_central_idem _ (ES_idem S) (ES_central S)
end Formalism.L2.SG.Pf.AllRowsES
