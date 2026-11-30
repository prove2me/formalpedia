-- Prove2me | Definitions.hex_0e.hex_7a.Def_MoserTardos_Indep
-- name    : MoserTardos_Indep
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T04:36:18.097493+00:00
-- url     : https://prove2.me/theorems/0e7af5e4-0286-4d68-86b2-1c0c812e9df4
-- title:
--   Indep
-- statement:
--   Definitions and structural lemmas for Indep, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Indep.lean

module
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos
open Finset Pseudorandom
variable {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] {Q : κ → α → ℝ}
end MoserTardos


