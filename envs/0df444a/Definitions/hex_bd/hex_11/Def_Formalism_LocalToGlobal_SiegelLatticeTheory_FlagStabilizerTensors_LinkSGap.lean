-- Prove2me | Definitions.hex_bd.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSGap
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSGap
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:04:39.272485+00:00
-- url     : https://prove2.me/theorems/bd119a65-bf2d-5fa8-89f3-07cc784d91fe
-- title:
--   Link SGap
-- statement:
--   Definitions and structural lemmas for Link SGap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/LinkSGap.lean

import Mathlib
import Definitions.hex_92.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LinkSFinalP
import Definitions.hex_2c.hex_77.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopRowSF
import Definitions.hex_46.hex_39.Def_Formalism_SharpRestriction_SmoothDesignExistence_FirstSectionHypothesesAtFamilyConstants
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
namespace Formalism.L2.SG.ThmSOwn
def CT (𝒞 : FamClass) : FamClass := fun Fm => 𝒞 Fm ∧ TuSize Fm
def selT {𝒞 : FamClass} (sel : SSel 𝒞) : SSel (CT 𝒞) := fun Fm h => sel Fm h.1
end Formalism.L2.SG.ThmSOwn


