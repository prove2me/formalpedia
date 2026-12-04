-- Prove2me | Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
-- name    : GroundTheory_PAdicHodge_SenTateCharacters
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T15:47:02.83776+00:00
-- url     : https://prove2.me/theorems/91fc0b83-f12f-5e92-8afe-4b923aa5121b
-- title:
--   Sen Tate Characters
-- statement:
--   Definitions and structural lemmas for Sen Tate Characters, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharacters.lean

import Mathlib
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Definitions.hex_52.hex_95.Def_GroundTheory_PAdicHodge_SenTateCharQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.PAdicHodge
open CyclNorms GroundTheory.LocalField ValuativeRel SenTateChar
variable {p : ℕ} [hp : Fact p.Prime]
namespace SenTateChar
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
end SenTateChar
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
end GroundTheory.PAdicHodge


