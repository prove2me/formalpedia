-- Prove2me | Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T01:23:46.713385+00:00
-- url     : https://prove2.me/theorems/e9ed64e0-a9be-5e94-9583-dc463d292da6
-- title:
--   Mem Closure Special Unitary Supported At Places
-- statement:
--   Definitions and structural lemmas for Mem Closure Special Unitary Supported At Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open Filter Topology
namespace GlobalTheory.SUTrunc
section Mat
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {e : R}
end Mat
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.SUTrunc
end


