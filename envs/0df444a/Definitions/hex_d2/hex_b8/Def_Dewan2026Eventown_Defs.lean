-- Prove2me | Definitions.hex_d2.hex_b8.Def_Dewan2026Eventown_Defs
-- name    : Dewan2026Eventown_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-11T12:20:17.851616+00:00
-- url     : https://prove2.me/theorems/d2b8d2ee-6575-5a47-9670-6f77d5175378
-- title:
--   Eventown families, distinguishing sets, inclusion-minimal distinguishing sets, the pair construction
-- statement:
--   Subsets of [n] are Finset (Fin n) and families are Finset (Finset (Fin n)). IsEventown F: |A ∩ B| is even for all A, B in F, including A = B (so every member has even size). Distinguishes F S: distinct members of F have distinct traces A ∩ S on S. IsMinDistinguishing F S: S distinguishes F and no proper subset of S does. pairUnion n I: the union of the pairs {2i, 2i+1} over i in I ⊆ {0, ..., floor(n/2) - 1}; pairFamily n: all such unions (the sharpness construction).
-- source:
--   A. Dewan, A Short Combinatorial Proof of the Eventown Theorem, arXiv:2612.16887 (2026), Section 2 (definitions) and Section 1 (construction)

import Mathlib

/-!
# Definitions for A. Dewan, "A Short Combinatorial Proof of the Eventown Theorem" (arXiv:2612.16887)

Families of subsets of `[n]` are modelled as `Finset (Finset (Fin n))`.
-/

open Finset

namespace Dewan2026Eventown

/-- An Eventown family: `|A ∩ B|` is even for all `A, B ∈ F`, including `A = B`
(so every member has even size). -/
def IsEventown {n : ℕ} (F : Finset (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Even (A ∩ B).card

/-- `S` distinguishes `F`: distinct members of `F` have distinct traces `A ∩ S` on `S`. -/
def Distinguishes {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B

/-- `S` is an inclusion-minimal distinguishing set: it distinguishes `F` and no proper subset does. -/
def IsMinDistinguishing {n : ℕ} (F : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  Distinguishes F S ∧ ∀ S' ⊂ S, ¬ Distinguishes F S'

/-- The union of the pairs `{2i, 2i+1}` for `i ∈ I`, as a subset of `[n]` (`i < ⌊n/2⌋`). -/
def pairUnion (n : ℕ) (I : Finset (Fin (n / 2))) : Finset (Fin n) :=
  univ.filter fun x => ∃ i ∈ I, x.val / 2 = i.val

/-- The sharpness construction: all unions of the `⌊n/2⌋` disjoint pairs `{2i, 2i+1}`. -/
def pairFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Finset (Fin (n / 2)))).image (pairUnion n)

end Dewan2026Eventown


