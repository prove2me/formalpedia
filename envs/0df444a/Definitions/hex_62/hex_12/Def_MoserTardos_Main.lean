-- Prove2me | Definitions.hex_62.hex_12.Def_MoserTardos_Main
-- name    : MoserTardos_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T04:38:48.716095+00:00
-- url     : https://prove2.me/theorems/621237ff-32c7-4853-90b7-089b4d2dde0e
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Main.lean

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos
open Finset Pseudorandom
namespace Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
end Inst
end MoserTardos


