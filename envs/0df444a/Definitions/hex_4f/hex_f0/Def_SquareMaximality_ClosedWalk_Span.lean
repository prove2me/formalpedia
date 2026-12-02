-- Prove2me | Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
-- name    : SquareMaximality_ClosedWalk_Span
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:29:31.633164+00:00
-- url     : https://prove2.me/theorems/4ff05578-9996-589c-a6ef-f99e541cd943
-- title:
--   Span
-- statement:
--   Definitions and structural lemmas for Span, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Span.lean

import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace ClosedWalk
def takeOne {n t : ℕ} (γ : OneWord n) (ht : t ≤ n) : OneWord t :=
  fun i => γ ⟨i.1, lt_of_lt_of_le i.2 ht⟩
def bridgeSubtypeEquivMem (n : ℕ) :
    { γ : OneWord n // IsBridge γ } ≃ { γ : OneWord n // γ ∈ bridges n } where
  toFun γ := ⟨γ.1, mem_bridges.mpr γ.2⟩
  invFun γ := ⟨γ.1, mem_bridges.mp γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end ClosedWalk
end SquareMaximality


