-- Prove2me | Definitions.hex_7d.hex_a9.Def_Erdos338_Solution
-- name    : Erdos338_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T01:00:53.877456+00:00
-- url     : https://prove2.me/theorems/7da9e22d-8f93-4516-983d-caca8b479b92
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Veljko Janoski (veljjanoski/erdos338-palomar; includes Kneser's theorem adapted under Apache-2.0 from Mantas Baksys and Yael Dillies in YaelDillies/misc-yd and definitions under Apache-2.0 from google-deepmind/formal-conjectures; see pinned LICENSE and README.md)'s pinned Erdos Problem 338: restricted order of robust sets of positive lower density development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/veljjanoski/erdos338-palomar/blob/a699263d0f7cdce0e5b3026bce86eab30973d0f8/Solution.lean

module
public import Mathlib
public import Definitions.hex_9d.hex_08.Def_Erdos338
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Filter
open scoped Topology
namespace Set
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b
end Set
namespace Erdos338
def HasOrder (A : Set ℕ) (h : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Multiset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ h ∧ S.sum = m
def HasRestrictedOrder (A : Set ℕ) (t : ℕ) : Prop :=
  ∀ᶠ m in atTop, ∃ S : Finset ℕ, (∀ x ∈ S, x ∈ A) ∧ S.card ≤ t ∧ ∑ x ∈ S, x = m
end Erdos338


