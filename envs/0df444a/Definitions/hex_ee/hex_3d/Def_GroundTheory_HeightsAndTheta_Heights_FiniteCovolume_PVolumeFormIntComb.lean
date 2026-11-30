-- Prove2me | Definitions.hex_ee.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVolumeFormIntComb
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PVolumeFormIntComb
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-25T02:36:35.010798+00:00
-- url     : https://prove2.me/theorems/ee3da1fa-aee4-465b-9ffb-68b66a7b16de
-- title:
--   PVolume Form Int Comb
-- statement:
--   Definitions and structural lemmas for PVolume Form Int Comb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PVolumeFormIntComb.lean

import Mathlib
import Definitions.hex_21.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_SecondCountableTopologyArchUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (d : ℕ) [Fact (finrank ℝ V = d)]
end GroundTheory.Heights₂.Heights.FiniteCovolume


