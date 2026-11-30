-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_detIdeal_succ_a585f03059f7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:05:16.092502+00:00
-- url     : https://prove2.me/submissions/f289f47c-9871-4b22-bbca-f31680702a0c

import Mathlib
import Definitions.hex_13.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeIdeal
import Definitions.hex_3b.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeDetIdeal
import Theorems.hex_29.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_mul_le_detIdeal_3ee82f110680
import Theorems.hex_01.hex_01.Thm_P2M_GroundTheory_Heights__Heights_detIdeal_le_mul_d27bb24d5555

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField Matrix
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution {r : ℕ} (E : Submodule (𝓞 K) (Fin (r + 1) → 𝓞 K)) :
    detIdeal E = E.map (LinearMap.proj 0) * detIdeal (E.comap (consZero r)) :=
  le_antisymm (detIdeal_le_mul E) (mul_le_detIdeal E)
end GroundTheory.Heights₂.Heights
