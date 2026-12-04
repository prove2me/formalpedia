-- Prove2me | Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PHomogeneousDifferenceLinear
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:12:19.335691+00:00
-- url     : https://prove2.me/theorems/50be644a-220f-5e20-8116-96a0ef9653aa
-- title:
--   PHomogeneous Difference Linear
-- statement:
--   Definitions and structural lemmas for PHomogeneous Difference Linear, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PHomogeneousDifferenceLinear.lean

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
namespace GlobalTheory.PHomCalc
def RightAffine (f : ℝ → ℝ) (r k : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc r (r + δ), f t = f r + k * (t - r)
end GlobalTheory.PHomCalc


