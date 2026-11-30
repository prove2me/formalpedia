-- Prove2me | Definitions.hex_ef.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SigmaDecomposition
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SigmaDecomposition
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:27:08.295631+00:00
-- url     : https://prove2.me/theorems/ef85b64c-318b-500c-a1fb-110581f02568
-- title:
--   Sigma Decomposition
-- statement:
--   Definitions and structural lemmas for Sigma Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/LocalWeightCharts/SigmaDecomposition.lean

import Definitions.hex_1f.hex_b2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_WavePacketL1L2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Matrix
open scoped InnerProductSpace
namespace WlocSk
section Cayley
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
end Cayley
end WlocSk


