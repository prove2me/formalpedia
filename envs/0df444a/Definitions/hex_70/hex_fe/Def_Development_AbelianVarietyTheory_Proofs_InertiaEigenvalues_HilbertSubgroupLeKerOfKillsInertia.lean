-- Prove2me | Definitions.hex_70.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HilbertSubgroupLeKerOfKillsInertia
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HilbertSubgroupLeKerOfKillsInertia
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:30.104487+00:00
-- url     : https://prove2.me/theorems/70fecbfb-a12d-4ee1-a2ea-4aad7af19114
-- title:
--   Hilbert Subgroup Le Ker Of Kills Inertia
-- statement:
--   Definitions and structural lemmas for Hilbert Subgroup Le Ker Of Kills Inertia, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HilbertSubgroupLeKerOfKillsInertia.lean

import Mathlib
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_5b.hex_f8.Def_ReciprocityTheory_NeutralLocalFields_HilbertClassField
import Definitions.hex_2b.hex_14.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_HilbertClassFieldA
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.HilbertClassField
open Pointwise
namespace GlobalTheory.HilbertKill
end GlobalTheory.HilbertKill


