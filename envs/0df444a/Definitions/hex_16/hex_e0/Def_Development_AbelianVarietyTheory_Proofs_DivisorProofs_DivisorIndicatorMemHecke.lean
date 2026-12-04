-- Prove2me | Definitions.hex_16.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorIndicatorMemHecke
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorIndicatorMemHecke
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:23.958899+00:00
-- url     : https://prove2.me/theorems/16e07766-6b06-508c-be79-1b473a56e771
-- title:
--   Divisor Indicator Mem Hecke
-- statement:
--   Definitions and structural lemmas for Divisor Indicator Mem Hecke, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisorIndicatorMemHecke.lean

import Mathlib
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfPolarized
import Definitions.hex_a0.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZpowMemOfValOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG GlobalTheory.SphPar GlobalTheory.CuspRep
namespace GlobalTheory.SphGal
section Local
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
end Local
end GlobalTheory.SphGal
end


