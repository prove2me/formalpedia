-- Prove2me | Definitions.hex_19.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaOfPow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T17:23:09.21769+00:00
-- url     : https://prove2.me/theorems/197b0d12-51ac-5ff8-8299-2fb4d7553b37
-- title:
--   Theta Of Pow
-- statement:
--   Definitions and structural lemmas for Theta Of Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaOfPow.lean

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory.GLq.LabelModel
variable (g : ℕ) [hg : Fact g.Prime]
noncomputable def E (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / ((g ^ d - 1 : ℕ) : ℂ))
end GlobalTheory.GLq.LabelModel


