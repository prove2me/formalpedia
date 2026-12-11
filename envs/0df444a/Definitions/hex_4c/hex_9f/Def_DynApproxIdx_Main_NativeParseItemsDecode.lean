-- Prove2me | Definitions.hex_4c.hex_9f.Def_DynApproxIdx_Main_NativeParseItemsDecode
-- name    : DynApproxIdx_Main_NativeParseItemsDecode
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T13:59:22.141739+00:00
-- url     : https://prove2.me/theorems/4c9f0826-5c95-578a-8211-9c5888178d87
-- title:
--   Decode symbols represented by numeric parse items
-- statement:
--   For a duplicate-free vocabulary and a list of input IDs spelling symbols, the numeric pass's run or half-compression items represent exactly the symbols produced by that compression step. In the half pass, the supplied side bits agree with membership in the selected symbol class.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; correctness of the run-compression and shared half-compression formation rules.

import Definitions.hex_c6.hex_c9.Def_DynApproxIdx_Main_NativeInternedParsePass
import Definitions.hex_94.hex_46.Def_DynApproxIdx_Main_SharedRecompression

namespace DynApproxIdx.Main.NativeParseItemsDecode
open NumericParsePass NativeNumericFormation NativeInternedParsePass
open Classical

/-- The locally formed run/half items retain their represented symbols: a kept item denotes its
old name, while a newly formed item denotes the corresponding run or cross-class pair. -/
def Spec : Prop :=
  ∀ (mode : Pass) (L : List ParseSymbol) (S : Finset ParseSymbol) (side : ℕ→Bool)
    (ids : List ℕ) (ss : List ParseSymbol),
    L.Nodup → spells L ids ss →
    (mode=Pass.pairs → ∀ i x,L[i]?=some x → (side i=true ↔ x∈S)) →
    List.Forall₂ (fun item sym=>target L item=some sym) (items mode side ids) (symbols mode S ss)
end DynApproxIdx.Main.NativeParseItemsDecode


