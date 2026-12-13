-- Prove2me | Definitions.hex_40.hex_7b.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryMemoryFrame
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryMemoryFrame
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T08:16:13.753972+00:00
-- url     : https://prove2.me/theorems/407bc145-399f-566a-84a2-2ac9c8b7b874
-- title:
--   The global dictionary image is preserved by a high-memory frame
-- statement:
--   If a state preserves every cell at address at least 128, it preserves the persistent global dictionary image, including its cursor, root placement, vocabulary model, and reachable-record floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, §3 and Appendix B. Persistent dictionary memory-frame invariant for the proof of Theorem 1.1.

import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryMemoryFrame
open NativeGoodGlobalDictionaryImage

/-- The persistent dictionary image depends only on the preserved high-memory frame. -/
def Spec : Prop :=
  ∀ (σ B top : ℕ) (s d : RangeTree.RAM.NatState),
    Holds σ B top s →
    (∀ j, 128 ≤ j → d.mem j = s.mem j) →
    Holds σ B top d

end DynApproxIdx.Main.NativeGoodGlobalDictionaryMemoryFrame


