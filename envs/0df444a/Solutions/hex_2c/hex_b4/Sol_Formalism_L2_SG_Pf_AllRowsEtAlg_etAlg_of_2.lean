-- Prove2me | solution 2 for Formalism.L2.SG.Pf.AllRowsEtAlg.etAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:25.264279+00:00
-- url     : https://prove2.me/submissions/8fdd3c89-7218-4c4d-8cdd-1e03f8f53949

import Mathlib
import Definitions.hex_fe.hex_55.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsES
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Theorems.hex_82.hex_78.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_eT_idem
import Theorems.hex_f3.hex_2f.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_eT_inv
import Theorems.hex_a7.hex_a8.Thm_Formalism_L2_SG_Pf_AllRowsEtAlg_eT_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtAlg
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.unitaryCongruence
variable {D : D7} {X : HidaSetting D} (hS : Function.Surjective (rhoX X))
include hS
namespace Formalism.L2.SG.Pf.AllRowsEtAlg
theorem _root_.solution (S : Set (Tup2 D)) : EtAlg X S :=
  ⟨eT_idem hS S, eT_inv hS S, eT_pos hS S⟩
end Formalism.L2.SG.Pf.AllRowsEtAlg
