-- Prove2me | Definitions.hex_dc.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObjInhab
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObjInhab
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:19:21.512165+00:00
-- url     : https://prove2.me/theorems/dc3ff707-9bdc-58e2-bf50-b18251face87
-- title:
--   Real Obj Inhab
-- statement:
--   Definitions and structural lemmas for Real Obj Inhab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/RealObjInhab.lean

import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace Formalism.L2.SG.RealObj
example : Formalism.L2.SG.DataInst.signAux (K := ℤ) 2 1 [(1, 5), (2, 7)] = [(1, 5), (2, 7)] := by decide
example : Formalism.L2.SG.DataInst.signAux (K := ℤ) 3 1 [(1, 5), (1, 6), (2, 7)] = [(1, -5), (1, 6), (2, 7)] := by decide
example : Formalism.L2.SG.DataInst.signAux (K := ℤ) 3 1 (Formalism.L2.SG.DataInst.signAux 3 1 [(1, 5), (1, 6), (2, 7)]) =
    [(1, 5), (1, 6), (2, 7)] := by decide
end Formalism.L2.SG.RealObj


