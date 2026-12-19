-- Prove2me | Definitions.hex_5b.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_KFinMem
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_KFinMem
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:38:51.172555+00:00
-- url     : https://prove2.me/theorems/5b3a2506-fcec-5fd0-aa19-0a85829923a1
-- title:
--   KFin Mem
-- statement:
--   Definitions and structural lemmas for KFin Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/L2Cusps/KFinMem.lean

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_e3.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsApprox
import Definitions.hex_a4.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_StabFin
import Definitions.hex_4d.hex_e9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_PvFinHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum


