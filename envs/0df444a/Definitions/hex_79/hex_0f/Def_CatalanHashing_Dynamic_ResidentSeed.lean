-- Prove2me | Definitions.hex_79.hex_0f.Def_CatalanHashing_Dynamic_ResidentSeed
-- name    : CatalanHashing_Dynamic_ResidentSeed
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T14:36:13.210255+00:00
-- url     : https://prove2.me/theorems/790fa2c5-66ef-5b76-b871-1f8045104b62
-- title:
--   One-word polynomial fingerprints for a resident snapshot
-- statement:
--   Identify the word alphabet with the field of order 2^w. Encode a key as a polynomial whose final coefficient is one, evaluate it at a word-sized seed, and convert the result back to a word. A rebuild can select a seed from the finite alphabet that distinguishes its resident keys whenever one exists.
-- source:
--   An alternative resident-deletion encoding for the window construction in Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §8.2, https://arxiv.org/html/2611.05235v1#S8.SS2 . The deterministic polynomial seed selection is an additional argument.

import Definitions.hex_91.hex_8d.Def_CatalanHashing_Dynamic_WindowCharges

namespace CatalanHashing.Dynamic.ResidentSeed

open Polynomial

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Interpret the word alphabet as the field of the same cardinality. -/
noncomputable def fieldWord {w : ℕ} (hw : 0 < w) : Word w ≃ GaloisField 2 w := by
  classical
  letI := Fintype.ofFinite (GaloisField 2 w)
  apply Fintype.equivOfCardEq
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, GaloisField.card 2 w hw.ne']
  rw [Nat.card_eq_fintype_card]
  let e : Word w ≃ Fin (2^w) := ⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin _)

/-- The terminal coefficient one makes distinct word strings distinct polynomials. -/
noncomputable def keyPoly {K : Type} [Field K] : List K → K[X]
  | [] => 1
  | a::xs => C a + X * keyPoly xs

noncomputable def fingerprint {w : ℕ} (seed : Word w) (k : Key w) : Word w :=
  if hw : 0 < w then
    let e := fieldWord hw
    e.symm ((keyPoly (k.val.map e)).eval (e seed))
  else 0

noncomputable def seedFor {w : ℕ} (s : Finset (Key w)) : Word w := by
  classical
  exact if h : ∃ seed, Set.InjOn (fingerprint seed) (s : Set (Key w)) then h.choose else 0

end CatalanHashing.Dynamic.ResidentSeed


