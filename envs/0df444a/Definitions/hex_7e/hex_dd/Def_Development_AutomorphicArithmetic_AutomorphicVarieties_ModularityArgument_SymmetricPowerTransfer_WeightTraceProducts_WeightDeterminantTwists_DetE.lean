-- Prove2me | Definitions.hex_7e.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_DetE
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_DetE
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:19:20.299134+00:00
-- url     : https://prove2.me/theorems/7edda411-08e6-5b6d-976f-3e8aeb26fa60
-- title:
--   Det E
-- statement:
--   Definitions and structural lemmas for Det E, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/WeightDeterminantTwists/DetE.lean

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_69.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_TrProd
import Definitions.hex_a7.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_HomogeneousTraceDiagonal
import Definitions.hex_82.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_HOption
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial UpperTheory.V.Z.Sym.Wt


