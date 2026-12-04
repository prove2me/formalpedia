-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsKpp.blk_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:36:03.254009+00:00
-- url     : https://prove2.me/submissions/0532c12f-a177-4349-a02a-171544823f1b

import Mathlib
import Definitions.hex_16.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsFin
import Definitions.hex_cc.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DstarIdxPf
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsKpp
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsRhoX
  Formalism.L2.SG.Pf.AllRowsFin
variable {D : D7}
namespace Formalism.L2.SG.Pf.AllRowsKpp
theorem _root_.solution (rS k : ℕ) {i j : ℕ} (h : i ≤ j) : Formalism.MainNotions.StandardLattice.blk rS k i ≤ Formalism.MainNotions.StandardLattice.blk rS k j := by
  unfold Formalism.MainNotions.StandardLattice.blk
  split_ifs <;> omega
end Formalism.L2.SG.Pf.AllRowsKpp
