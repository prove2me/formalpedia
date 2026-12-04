-- Prove2me | Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
-- name    : GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:20:06.935271+00:00
-- url     : https://prove2.me/theorems/a1d1034c-85c6-5dda-85b5-246cc665296e
-- title:
--   Hecke Theorem Scaling
-- statement:
--   Definitions and structural lemmas for Hecke Theorem Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremScaling.lean

import Mathlib
import Definitions.hex_e1.hex_a3.Def_GroundTheory_GlobalFields_TateThesis_TateMainUnique
import Definitions.hex_27.hex_78.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourier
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
open scoped NumberField.AdeleRing nonZeroDivisors
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def discrNormConductor : ℝ := |(discr K : ℝ)| * (Ideal.absNorm χ.conductor : ℝ)
end HeckeCharacter
end
end GroundTheory.Global


