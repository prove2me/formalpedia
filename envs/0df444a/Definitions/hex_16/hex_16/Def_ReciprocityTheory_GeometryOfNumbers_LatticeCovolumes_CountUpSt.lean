-- Prove2me | Definitions.hex_16.hex_16.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
-- name    : ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountUpSt
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:20:44.966081+00:00
-- url     : https://prove2.me/theorems/1616db6d-9424-5a10-a574-bc5386e48449
-- title:
--   Count Up St
-- statement:
--   Definitions and structural lemmas for Count Up St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountUpSt.lean

import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory
open scoped ComplexOrder
def intBasisBound (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.sqrt (∑ a, ∑ σ : K →+* ℂ, ‖σ (RingOfIntegers.basis K a : K)‖ ^ 2)
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
end ReciprocityTheory.GeometryOfNumbersTheory


