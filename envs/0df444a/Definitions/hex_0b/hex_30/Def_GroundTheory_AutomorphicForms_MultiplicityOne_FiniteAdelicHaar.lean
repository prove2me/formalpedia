-- Prove2me | Definitions.hex_0b.hex_30.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicHaar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T16:10:59.841514+00:00
-- url     : https://prove2.me/theorems/0b305153-dc1f-567e-a68b-70e218adcb28
-- title:
--   Finite Adelic Haar
-- statement:
--   Definitions and structural lemmas for Finite Adelic Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/FiniteAdelicHaar.lean

import Mathlib
import Definitions.hex_6f.hex_23.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalHaar
import Definitions.hex_17.hex_16.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteAdelicDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology Filter Set IsDedekindDomain NumberField
namespace GroundTheory.Automorphic
namespace Whittaker
noncomputable section
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
end
end Whittaker
end GroundTheory.Automorphic


