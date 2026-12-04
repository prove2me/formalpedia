-- Prove2me | Definitions.hex_9b.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsRf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsRf
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T04:12:33.330001+00:00
-- url     : https://prove2.me/theorems/9ba2135b-86d8-509f-9a1c-88e675ebc35a
-- title:
--   Pval Form Exists Rf
-- statement:
--   Definitions and structural lemmas for Pval Form Exists Rf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PvalFormExistsRf.lean

import Mathlib
import Definitions.hex_2c.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PvalFormExistsOf
import Definitions.hex_e2.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_AmpIota
import Definitions.hex_c8.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NormChiNBi
import Definitions.hex_e5.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ActRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf
namespace Formalism.L2.SG.Pf.KernelOfEmbedding
variable {D : D7} {X : HidaSetting D} {Y : Formalism.L2.SG.Full.Full X}
variable {hF : FinX Y} (W : WittDat X) (hI : SIso D.s (sOf hF))
end Formalism.L2.SG.Pf.KernelOfEmbedding


