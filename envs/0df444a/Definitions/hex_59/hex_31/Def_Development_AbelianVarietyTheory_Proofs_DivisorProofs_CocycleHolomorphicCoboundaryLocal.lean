-- Prove2me | Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T10:18:29.824877+00:00
-- url     : https://prove2.me/theorems/59312eb5-2a28-427b-a5e2-0ecbca2f0522
-- title:
--   Cocycle Holomorphic Coboundary Local
-- statement:
--   Definitions and structural lemmas for Cocycle Holomorphic Coboundary Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CocycleHolomorphicCoboundaryLocal.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.RealPeriodCocycle
noncomputable def hurwitz (n : ℕ) (z : ℂ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * ∮ w in C(0, (2 * n + 1) * π),
    (1 / (w - 0) ^ (n + 1)) • (Complex.exp (w * z) / (Complex.exp w - 1))
noncomputable def guichard (α : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, iteratedDeriv n α 0 * hurwitz n z
section Main
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {U : Set E}
end Main
end GlobalTheory.RealPeriodCocycle


