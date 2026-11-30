-- Prove2me | Definitions.hex_45.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemOmAOfMemRA
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemOmAOfMemRA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:46:20.372549+00:00
-- url     : https://prove2.me/theorems/45325439-475b-5095-929f-ba8efa3f6737
-- title:
--   Mul Mem Om AOf Mem RA
-- statement:
--   Definitions and structural lemmas for Mul Mem Om AOf Mem RA, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulMemOmAOfMemRA.lean

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
namespace GlobalTheory.PD
section DualMono
variable {k : Type} [Field k] {F : Type} [Field F] [Algebra k F] {d : ℕ} {x : Fin (d + 1) → F}
variable {W W' : Type} [AddCommGroup W] [Module F W] [Module k W] [IsScalarTower k F W]
  [AddCommGroup W'] [Module F W'] [Module k W'] [IsScalarTower k F W']
end DualMono
end GlobalTheory.PD


