-- Prove2me | Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
-- name    : SquareMaximality_ClosedWalk_Reflection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:20:13.764436+00:00
-- url     : https://prove2.me/theorems/2719d60f-bb7d-5dad-9228-6a5251373eb5
-- title:
--   Reflection
-- statement:
--   Definitions and structural lemmas for Reflection, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Reflection.lean

import Definitions.hex_cd.hex_90.Def_SquareMaximality_ClosedWalk_OneDim
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def reflectAt {n : ℕ} (σ : ℕ) (γ : OneWord n) : OneWord n :=
  fun i => if i.1 < σ then γ i else !γ i
end ClosedWalk
end SquareMaximality


