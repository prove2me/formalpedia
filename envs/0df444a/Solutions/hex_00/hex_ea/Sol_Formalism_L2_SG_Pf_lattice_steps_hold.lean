-- Prove2me | solution 1 for Formalism.L2.SG.Pf.lattice_steps_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:19:32.832242+00:00
-- url     : https://prove2.me/submissions/5981fd4a-6bba-4e1d-8d86-9aa4a487975e

import Mathlib
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_48.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfG
import Definitions.hex_8c.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfZ
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_27.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictFinal
import Theorems.hex_0d.hex_82.Thm_Formalism_L2_SG_Pf_latRowLat
import Theorems.hex_a9.hex_64.Thm_Formalism_L2_SG_Pf_latSurj
import Theorems.hex_83.hex_16.Thm_Formalism_L2_SG_Closed_ClassFin_holds
import Theorems.hex_ce.hex_c1.Thm_Formalism_L2_SG_Pf_latInj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions
namespace Formalism.L2.SG.Pf
theorem _root_.solution : LatticeRowBijectionClassFinite := fun _ X hK u =>
  ⟨latRowLat X u, latSurj X u, latInj X u, Formalism.L2.SG.Closed.ClassFin_holds X u hK⟩
end Formalism.L2.SG.Pf
