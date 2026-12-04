-- Prove2me | Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
-- name    : GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T18:44:26.479703+00:00
-- url     : https://prove2.me/theorems/10119d7c-3622-5d8f-a0ba-8517f0aabd61
-- title:
--   Hecke Theorem Conj
-- statement:
--   Definitions and structural lemmas for Hecke Theorem Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean

import Mathlib
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
end HeckeCharacter
end
end GroundTheory.Global


