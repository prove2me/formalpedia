-- Prove2me | Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
-- name    : GroundTheory_AutomorphicForms_MultiplicityOne_Injective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T23:09:10.100834+00:00
-- url     : https://prove2.me/theorems/65e63ad7-0099-58c9-8e58-76e3472f2aa8
-- title:
--   Injective
-- statement:
--   Definitions and structural lemmas for Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Injective.lean

import Mathlib
import Definitions.hex_c6.hex_18.Def_GroundTheory_AutomorphicForms_FourierWhittaker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
namespace GroundTheory.Automorphic
noncomputable section
namespace MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
end MultiplicityOne
end
end GroundTheory.Automorphic


