-- Prove2me | Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T04:29:56.29798+00:00
-- url     : https://prove2.me/theorems/fa24e855-cafd-4d20-818f-ca47eb72024f
-- title:
--   Good Of
-- statement:
--   Definitions and structural lemmas for Good Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/GoodOf.lean

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.E
open PowerSeries
namespace GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
section ring
variable {O : Type} [CommRing O]
end ring
end GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace GoodPlacesAlt
section lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
end lat
end GoodPlacesAlt
namespace GoodPlacesAlt
end GoodPlacesAlt
namespace GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
section sat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
def satP (i : ZMod n) (k : ℕ) {r : ℕ} (b : Fin r → PowerSeries O) (x : V) : Prop :=
  ∃ m : Fin r → V, (∀ t, m t ∈ L.N i) ∧ x = ∑ t, b t • L.phiIt i k (m t)
end sat
end GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
section hh
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
def hhA (ℓ : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => hhA ℓ r + (1 + padicValNat ℓ (r + 1))
end hh
end GoodPlacesAlt
open IdempotentNormalFormsRhoFacts GoodPlacesAlt
namespace GoodPlacesAlt
open IdempotentNormalFormsRhoFacts
section f1b_abs
variable {R : Type} [CommRing R] {V : Type} [AddCommGroup V] [Module R V]
end f1b_abs
section f1b_lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
def f1bIt (t : ZMod n → V) : ℕ → ZMod n → V
  | 0 => t
  | k + 1 => fun i => L.φ i (f1bIt t k (i - 1))
end f1b_lat
end GoodPlacesAlt
namespace GoodPlacesAlt
section e4u
variable {R : Type} [CommRing R]
variable [IsLocalRing R]
end e4u
end GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
namespace GoodPlacesAlt
section cp
variable {O : Type} [CommRing O]
def cpI (l : O) (m : ℕ) : Ideal (PowerSeries O) where
  carrier := {f | ∀ k, k < m → l ^ (m - k) ∣ coeff k f}
  add_mem' := fun ha hb k hk => by rw [map_add]; exact dvd_add (ha k hk) (hb k hk)
  zero_mem' := fun k _ => by simp
  smul_mem' := fun a f hf k hk => by
    rw [smul_eq_mul, coeff_mul]
    refine Finset.dvd_sum fun p hp => ?_
    have h2 : p.2 ≤ k := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      omega
    exact Dvd.dvd.mul_left ((pow_dvd_pow l (by omega)).trans (hf p.2 (by omega))) _
end cp
section cplat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
end cplat
end GoodPlacesAlt
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
end Formalism.ExponentWindows.E


