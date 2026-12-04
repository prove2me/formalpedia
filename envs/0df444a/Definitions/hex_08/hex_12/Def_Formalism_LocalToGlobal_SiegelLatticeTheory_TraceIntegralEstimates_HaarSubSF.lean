-- Prove2me | Definitions.hex_08.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSF
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSF
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:45:00.406196+00:00
-- url     : https://prove2.me/theorems/08122f5c-6ecb-56e0-aef2-2d4f7528541c
-- title:
--   Haar Sub SF
-- statement:
--   Definitions and structural lemmas for Haar Sub SF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSF.lean

import Mathlib
import Definitions.hex_35.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_FolnerJ2
import Definitions.hex_28.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSAsm
import Definitions.hex_a2.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSH
import Definitions.hex_7f.hex_d2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Matrix
namespace Formalism.L2.S.Pv.HaarSubS
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.EnergyAbs Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.Pf.WFL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Formalism.L2.S.Pv.HaarSubS


