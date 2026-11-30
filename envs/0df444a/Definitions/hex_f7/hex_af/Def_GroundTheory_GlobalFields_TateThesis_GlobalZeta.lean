-- Prove2me | Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
-- name    : GroundTheory_GlobalFields_TateThesis_GlobalZeta
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:05:14.574941+00:00
-- url     : https://prove2.me/theorems/f7affeec-292a-5bdd-bf95-5adfdf479c8c
-- title:
--   Global Zeta
-- statement:
--   Definitions and structural lemmas for Global Zeta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZeta.lean

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
def globalZeta (f : 𝔸[K] → ℂ) (χ : HeckeCharacter K) (s : ℂ) : ℂ :=
  ∫ x, f x * (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ s ∂ideleMeasure K
end
end GroundTheory.Global


