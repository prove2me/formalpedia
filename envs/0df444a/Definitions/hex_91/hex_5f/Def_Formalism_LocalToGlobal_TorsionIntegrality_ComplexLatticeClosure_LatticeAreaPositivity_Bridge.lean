-- Prove2me | Definitions.hex_91.hex_5f.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
-- name    : Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LatticeAreaPositivity_Bridge
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:33:00.764049+00:00
-- url     : https://prove2.me/theorems/915fefa1-5199-5beb-8b62-80d3097ab046
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/ComplexLatticeClosure/LatticeAreaPositivity/Bridge.lean

import Definitions.hex_61.hex_de.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_IsLatClosure
import Definitions.hex_3b.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_ExistsInitialThetaValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Th1.F2
open NumberField Polynomial
open scoped Pointwise
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory Formalism.MainNotions
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
end Formalism.L2.Th1.F2


