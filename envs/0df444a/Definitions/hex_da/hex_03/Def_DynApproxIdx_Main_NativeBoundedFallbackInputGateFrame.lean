-- Prove2me | Definitions.hex_da.hex_03.Def_DynApproxIdx_Main_NativeBoundedFallbackInputGateFrame
-- name    : DynApproxIdx_Main_NativeBoundedFallbackInputGateFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:21:23.577718+00:00
-- url     : https://prove2.me/theorems/da0350a8-3245-5bd8-9554-99f8a4a8a18f
-- title:
--   Bounded query input survives the fallback gate
-- statement:
--   If the physical fallback gate changes only control registers 7 and 8 while preserving the input tape and all other relevant memory, then a state satisfying the bounded fallback query-input contract still satisfies that contract after the gate.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3 and 9.

import Definitions.hex_07.hex_1d.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryInput

namespace DynApproxIdx.Main.NativeBoundedFallbackInputGateFrame
open DynBrooks
open RangeTree.RAM
open NativeBoundedFallbackQueryInput (Input)

def Spec : Prop :=
  ∀ (R frame a b tmp root inv k n : ℕ) (κ : QKind) (P tail : List ℕ)
    (s s' : NatState),
    Input R frame a b tmp root inv k n κ P tail s →
    (∀j, Outside 64 j → j≠7 → j≠8 → s'.mem j=s.mem j) →
    s'.input=s.input → Input R frame a b tmp root inv k n κ P tail s'
end DynApproxIdx.Main.NativeBoundedFallbackInputGateFrame


