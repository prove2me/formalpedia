-- Prove2me | Definitions.hex_42.hex_70.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAMGateFrame
-- name    : DynApproxIdx_Main_NativeBoundedFallbackQueryRAMGateFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T22:38:32.410876+00:00
-- url     : https://prove2.me/theorems/42703792-8d32-5123-9ae7-7dc2db1b3c95
-- title:
--   Transport bounded snapshot-query input through the rejected-query gate
-- statement:
--   If two machine states agree on the protected high-memory cells and have the same input stream, then a bounded fallback query RAM input transfers between them. The snapshot-read callback is independent of the entry state.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Section 9 and Appendix B.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM

namespace DynApproxIdx.Main.NativeBoundedFallbackQueryRAMGateFrame
open RangeTree.RAM
open NativeBoundedFallbackQueryRAM (Input)

def Spec : Prop :=
  ∀ (R frame B top root inv a b tmp k : ℕ) (x : Option SignatureArena.Bin)
    (names : List ParseSymbol) (P T tail : List ℕ) (κ : QKind) (s s' : NatState),
    Input R frame B top root inv a b tmp k x names P T tail κ s →
    (∀j,Outside 64 j → j≠7 → j≠8 → s'.mem j=s.mem j) →
    s'.input=s.input → Input R frame B top root inv a b tmp k x names P T tail κ s'
end DynApproxIdx.Main.NativeBoundedFallbackQueryRAMGateFrame


