-- Prove2me | Definitions.hex_e5.hex_a9.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
-- name    : CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsCen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:40.747921+00:00
-- url     : https://prove2.me/theorems/e5a9d20b-6d78-4454-be85-44a306eb3356
-- title:
--   Exists Cen
-- statement:
--   Definitions and structural lemmas for Exists Cen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/HeckeStandardModules/ExistsCen.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IntermediateField
open scoped Pointwise
noncomputable section
namespace CompanionTheory.PlaceDict
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
theorem int_mem (A : ValuationSubring Ω) (b : 𝓞 Ω) : (b : Ω) ∈ A := by
  have h : IsIntegral A (b : Ω) := b.isIntegral_coe.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2
theorem int_le (A : ValuationSubring Ω) (b : 𝓞 Ω) : A.valuation (b : Ω) ≤ 1 :=
  (A.valuation_le_one_iff _).2 (int_mem A b)
def cen (A : ValuationSubring Ω) : Ideal (𝓞 Ω) where
  carrier := {b | A.valuation (b : Ω) < 1}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    show A.valuation ((a : Ω) + b) < 1
    exact A.valuation.map_add_lt ha hb
  smul_mem' := fun c b hb => by
    show A.valuation ((c : Ω) * b) < 1
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (int_le A c) zero_le hb
theorem mem_cen {A : ValuationSubring Ω} {b : 𝓞 Ω} : b ∈ cen A ↔ A.valuation (b : Ω) < 1 := Iff.rfl
instance cen_prime (A : ValuationSubring Ω) : (cen A).IsPrime where
  ne_top' := fun h => by
    have : (1 : 𝓞 Ω) ∈ cen A := h ▸ Submodule.mem_top
    simp [mem_cen] at this
  mem_or_mem' := fun {a b} h => by
    by_contra hn
    rw [not_or, mem_cen, mem_cen, not_lt, not_lt] at hn
    rw [mem_cen, show ((a * b : 𝓞 Ω) : Ω) = (a : Ω) * b from rfl, map_mul,
      le_antisymm (int_le A a) hn.1, le_antisymm (int_le A b) hn.2, one_mul] at h
    exact lt_irrefl _ h
end CompanionTheory.PlaceDict


