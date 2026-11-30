-- Prove2me | Definitions.hex_c8.hex_f4.Def_Komlos_Translation
-- name    : Komlos_Translation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:31:17.994846+00:00
-- url     : https://prove2.me/theorems/c8f44391-ca2b-4c71-90b8-507373bcf927
-- title:
--   Translation
-- statement:
--   Definitions and structural lemmas for Translation, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Translation.lean

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]
noncomputable def tr (u : E) (P : E →₀ ℝ) : E →₀ ℝ :=
  Finsupp.equivMapDomain (Equiv.addRight u) P
@[simp] lemma tr_apply (u : E) (P : E →₀ ℝ) (x : E) : tr u P x = P (x - u) := by
  simp [tr, Equiv.addRight, sub_eq_add_neg]
lemma sum_tr (u : E) (P : E →₀ ℝ) {N : Type*} [AddCommMonoid N] (g : E → ℝ → N) :
    (tr u P).sum g = P.sum fun x r ↦ g (x + u) r :=
  Finsupp.sum_equivMapDomain _ _ _
lemma mass_tr (u : E) (P : E →₀ ℝ) : mass (tr u P) = mass P := by
  rw [mass, sum_tr, mass]
lemma IsDist.tr {P : E →₀ ℝ} (hP : IsDist P) (u : E) : IsDist (Komlos.tr u P) where
  nonneg x := by rw [tr_apply]; exact hP.nonneg _
  mass_eq := by rw [mass_tr, hP.mass_eq]
end Komlos


