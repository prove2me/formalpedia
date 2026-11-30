-- Prove2me | Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
-- name    : MoserTardos_GaltonWatson
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T04:36:13.32786+00:00
-- url     : https://prove2.me/theorems/aad4d735-a8a7-58e3-8d6d-4b645bf89ea4
-- title:
--   Galton Watson
-- statement:
--   Definitions and structural lemmas for Galton Watson, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos
open Finset
namespace Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
def Tr : ℕ → Fin n → Type
  | 0, _ => PEmpty
  | d + 1, j => (k : I.nbrIncl j) → Option (Tr d k)
noncomputable instance instFintypeTr : (d : ℕ) → (j : Fin n) → Fintype (I.Tr d j)
  | 0, _ => inferInstanceAs (Fintype PEmpty)
  | d + 1, j =>
    have := fun k : Fin n => instFintypeTr d k
    inferInstanceAs (Fintype ((k : I.nbrIncl j) → Option (I.Tr d k)))
noncomputable def weight (p : Fin n → ℝ) : (d : ℕ) → (j : Fin n) → I.Tr d j → ℝ
  | 0, _, τ => PEmpty.elim τ
  | d + 1, j, τ => p j * ∏ k : I.nbrIncl j, (match τ k with
      | none => 1
      | some σ => weight p d k σ)
end Inst
end MoserTardos


