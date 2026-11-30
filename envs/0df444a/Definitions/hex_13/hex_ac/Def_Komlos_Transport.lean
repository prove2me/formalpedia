-- Prove2me | Definitions.hex_13.hex_ac.Def_Komlos_Transport
-- name    : Komlos_Transport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:44:24.559604+00:00
-- url     : https://prove2.me/theorems/13ac35c1-3444-47a6-9b1f-0077089e4d13
-- title:
--   Transport
-- statement:
--   Definitions and structural lemmas for Transport, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Transport.lean

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finsupp Finset
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
noncomputable def push (e : E →+ F) (he : Function.Injective e) (P : E →₀ ℝ) : F →₀ ℝ :=
  Finsupp.embDomain ⟨e, he⟩ P
variable {e : E →+ F} {he : Function.Injective e}
lemma sum_push {N : Type*} [AddCommMonoid N] (P : E →₀ ℝ) (g : F → ℝ → N) :
    (push e he P).sum g = P.sum fun x r ↦ g (e x) r := Finsupp.sum_embDomain
lemma mass_push (P : E →₀ ℝ) : mass (push e he P) = mass P := by
  rw [mass, sum_push, mass]
lemma IsDist.push {P : E →₀ ℝ} (hP : IsDist P) : IsDist (Komlos.push e he P) where
  nonneg y := by
    rw [Komlos.push, embDomain_apply]
    split_ifs
    exacts [hP.nonneg _, le_rfl]
  mass_eq := by rw [mass_push, hP.mass_eq]
end Komlos


