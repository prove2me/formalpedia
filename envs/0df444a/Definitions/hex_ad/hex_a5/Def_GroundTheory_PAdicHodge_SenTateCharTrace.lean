-- Prove2me | Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
-- name    : GroundTheory_PAdicHodge_SenTateCharTrace
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:36:13.003433+00:00
-- url     : https://prove2.me/theorems/ada567c7-f634-5c0a-aded-485818b9a8db
-- title:
--   Sen Tate Char Trace
-- statement:
--   Definitions and structural lemmas for Sen Tate Char Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTrace.lean

import Mathlib
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Definitions.hex_6c.hex_f8.Def_GroundTheory_PAdicHodge_SenTateCharStep
import Definitions.hex_52.hex_3c.Def_GroundTheory_PAdicHodge_SenTateCharClosure
import Theorems.hex_f5.hex_30.Thm_GroundTheory_PAdicHodge_SenTateChar_charP_residueField_of_valuativeExtension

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
namespace SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime]
instance charP_residueField_intermediateField (K : IntermediateField ℚ_[p] (PadicAlgCl p))
    [FiniteDimensional ℚ_[p] K] : CharP 𝓀[K] p :=
  charP_residueField_of_valuativeExtension p K
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
end SenTateChar
end GroundTheory.PAdicHodge


