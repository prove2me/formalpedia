-- Prove2me | Definitions.hex_a9.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarSubIsHaarS
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HaarSubIsHaarS
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:35:47.571324+00:00
-- url     : https://prove2.me/theorems/a9c8ffdc-9ef1-5e8a-97cb-d71d9c318811
-- title:
--   Haar Sub Is Haar S
-- statement:
--   Definitions and structural lemmas for Haar Sub Is Haar S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HaarSubIsHaarS.lean

import Mathlib
import Definitions.hex_9a.hex_3a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacobianCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n : ℕ} {ε : Fin n → Bool}
def haarSub (G : Subgroup (Formalism.REAL.UJ ε)) (hG : IsClosed (G : Set (Formalism.REAL.UJ ε))) : Measure (Formalism.REAL.UJ ε) :=
  haveI : LocallyCompactSpace G := hG.isClosedEmbedding_subtypeVal.locallyCompactSpace
  (Measure.haar : Measure G).map Subtype.val
end Formalism.L2.SG.RealObj.InfCut.ProductExactness


