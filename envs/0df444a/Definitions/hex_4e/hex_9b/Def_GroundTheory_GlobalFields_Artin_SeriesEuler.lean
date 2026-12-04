-- Prove2me | Definitions.hex_4e.hex_9b.Def_GroundTheory_GlobalFields_Artin_SeriesEuler
-- name    : GroundTheory_GlobalFields_Artin_SeriesEuler
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:42:58.398584+00:00
-- url     : https://prove2.me/theorems/4e9bf6b8-dc31-5a0c-9e9e-a813987175ad
-- title:
--   Series Euler
-- statement:
--   Definitions and structural lemmas for Series Euler, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/SeriesEuler.lean

import Mathlib
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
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
open IsDedekindDomain NumberField Polynomial
namespace GroundTheory.Global
section Det
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
end Det
variable {K L V : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
end GroundTheory.Global


