-- Prove2me | Definitions.hex_f4.hex_3c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_EqLagIff
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:31:12.999805+00:00
-- url     : https://prove2.me/theorems/f43c11f4-3b00-43a6-9bf5-a87740b78d42
-- title:
--   Eq Lag Iff
-- statement:
--   Definitions and structural lemmas for Eq Lag Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/EqLagIff.lean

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
open Polynomial
namespace UpperTheory.V.AlgebraTools
def lag {R E ι : Type*} [CommRing R] [Ring E] [Algebra R E] [Fintype ι] [DecidableEq ι]
    (a : ι → R) (P : E) (i : ι) : E :=
  Ring.inverse (∏ j ∈ Finset.univ.erase i, (a i - a j)) •
    aeval P (∏ j ∈ Finset.univ.erase i, (X - C (a j)))
example (R : Type) [CommRing R] (a : Unit → R) (P : R) : lag a P () = 1 := by
  have : (Finset.univ : Finset Unit).erase () = ∅ := rfl
  simp [lag, this]
def pat {ι : Type*} (R : Type*) [CommRing R] (p : ι → ι → Prop) : Submodule R (Matrix ι ι R) where
  carrier := {X | ∀ i j, ¬ p i j → X i j = 0}
  add_mem' := fun hX hY i j h => by simp [hX i j h, hY i j h]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c X hX i j h => by simp [hX i j h]
theorem mem_pat {ι R : Type*} [CommRing R] {p : ι → ι → Prop} {X : Matrix ι ι R} :
    X ∈ pat R p ↔ ∀ i j, ¬ p i j → X i j = 0 := Iff.rfl
example {ι R : Type} [CommRing R] : pat R (fun _ _ : ι => True) = ⊤ := by
  ext X; simp [mem_pat]
end UpperTheory.V.AlgebraTools


