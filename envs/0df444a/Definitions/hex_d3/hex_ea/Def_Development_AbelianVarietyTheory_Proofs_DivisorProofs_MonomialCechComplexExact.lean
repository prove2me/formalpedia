-- Prove2me | Definitions.hex_d3.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCechComplexExact
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonomialCechComplexExact
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T20:48:29.748132+00:00
-- url     : https://prove2.me/theorems/d3ea2cc4-91c3-5259-892d-5e18cb5b71e5
-- title:
--   Monomial Cech Complex Exact
-- statement:
--   Definitions and structural lemmas for Monomial Cech Complex Exact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonomialCechComplexExact.lean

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
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
set_option autoImplicit false
namespace GlobalTheory.MonoCech
variable {ι : Type} [LinearOrder ι] {E : Type} [AddCommGroup E]
def cone (i : ι) (c : Finset ι → E) : Finset ι → E := fun t =>
  if i ∈ t then 0 else cubeSign (insert i t) i • c (insert i t)
end GlobalTheory.MonoCech
namespace GlobalTheory.MonoCech
end GlobalTheory.MonoCech


