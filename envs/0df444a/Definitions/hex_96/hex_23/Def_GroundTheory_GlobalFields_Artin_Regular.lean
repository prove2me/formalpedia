-- Prove2me | Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
-- name    : GroundTheory_GlobalFields_Artin_Regular
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:17:54.344205+00:00
-- url     : https://prove2.me/theorems/9623e06f-943d-5a51-b303-8783af899def
-- title:
--   Regular
-- statement:
--   Definitions and structural lemmas for Regular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Regular.lean

import Mathlib
import Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
import Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
namespace GroundTheory.Global.Artin
section Regular
variable {G : Type*} [Group G]
section Finite
variable [Fintype G]
end Finite
variable (G) in

def charDegree (χ : G → ℂ) : ℕ := ⌊(χ 1).re⌋₊
end Regular
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
end GroundTheory.Global.Artin


