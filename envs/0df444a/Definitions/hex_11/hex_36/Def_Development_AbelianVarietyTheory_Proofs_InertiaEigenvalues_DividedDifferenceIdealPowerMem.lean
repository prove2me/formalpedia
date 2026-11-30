-- Prove2me | Definitions.hex_11.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMem
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DividedDifferenceIdealPowerMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:57:13.362743+00:00
-- url     : https://prove2.me/theorems/11363862-e5bd-4a82-95b2-171ac6480823
-- title:
--   Divided Difference Ideal Power Mem
-- statement:
--   Definitions and structural lemmas for Divided Difference Ideal Power Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DividedDifferenceIdealPowerMem.lean

import Mathlib
import Definitions.hex_60.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfEvalNatCastAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.FilCoeff
noncomputable def binPoly {R : Type} [CommRing R] (y : R) (s : ℕ) : R[X] :=
  ∑ j ∈ Finset.range s, C (y ^ j * Ring.inverse ((j.factorial : ℕ) : R)) * descPochhammer R j
end GlobalTheory.FilCoeff


