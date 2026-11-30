-- Prove2me | Definitions.hex_ee.hex_23.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond
-- name    : Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IrreducibleSpans_CostCond
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:22:47.916496+00:00
-- url     : https://prove2.me/theorems/ee233c21-1bad-4f19-a821-6603d4cd0796
-- title:
--   Cost Cond
-- statement:
--   Definitions and structural lemmas for Cost Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/IrreducibleSpans/CostCond.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace KStar.Schema
variable {A B G : Type*} [CommRing A] [CommRing B]
def IsCost (ℓ : A) (E : G → A) : Prop :=
  ∀ I : Ideal A, (∀ g, E g - 1 ∈ I) → ℓ ∈ I
def IsCost' (ℓ : A) (E : G → A) : Prop :=
  ℓ ∈ Ideal.span (Set.range fun g => E g - 1)
theorem isCost_of_dvd {ℓ : A} {E : G → A} (g : G) (h : E g - 1 ∣ ℓ) : IsCost ℓ E :=
  fun I hI => I.mem_of_dvd h (hI g)
theorem IsCost.dvd_of_forall {ℓ a : A} {E : G → A} (h : IsCost ℓ E) (ha : ∀ g, a ∣ E g - 1) :
    a ∣ ℓ :=
  Ideal.mem_span_singleton.mp (h _ fun g => Ideal.mem_span_singleton.mpr (ha g))
example : IsCost (2 : ℤ) (fun _ : Unit => (3 : ℤ)) := isCost_of_dvd () (by norm_num)
example : ¬ IsCost (1 : ℤ) (fun _ : Unit => (3 : ℤ)) := fun h => by
  have := h.dvd_of_forall (a := 2) fun _ => by norm_num
  norm_num at this
end KStar.Schema


