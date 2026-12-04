-- Prove2me | solution 1 for Formalism.L2.SG.Pf.latRowLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:06:26.150067+00:00
-- url     : https://prove2.me/submissions/20424598-4815-4dd8-afc3-8f7e776b5e65

import Mathlib
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Definitions.hex_48.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfG
import Definitions.hex_8c.hex_bc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZPfZ
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_27.hex_23.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictFinal
import Theorems.hex_29.hex_a1.Thm_Formalism_L2_SG_Pf_LatDictZ_lattice_genus
import Theorems.hex_a0.hex_bf.Thm_Formalism_L2_SG_Pf_latRowLat_of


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
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u : D.what₂.Word) : LatRowLat X u :=
  latRowLat_of LatDictZ.lattice_genus X u
end Formalism.L2.SG.Pf
