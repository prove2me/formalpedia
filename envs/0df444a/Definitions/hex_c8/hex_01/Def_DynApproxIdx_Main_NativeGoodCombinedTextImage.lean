-- Prove2me | Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage
-- name    : DynApproxIdx_Main_NativeGoodCombinedTextImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T08:24:32.284154+00:00
-- url     : https://prove2.me/theorems/c8010c76-0543-558b-97aa-df12d052bd25
-- title:
--   Initialize and preserve the combined fallback, parse, and name-dictionary image
-- statement:
--   The good-mode persistent image can include both the existing fallback and parse hierarchy and the separate global name dictionary. Initialization provides both images together; every stable high-memory scan preserves both, including the global dictionary's root placement and reachable-record floor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, §3 and Appendices A–B. Persistent-state invariant for the good mode in the proof of Theorem 1.1.

import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage
import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage

namespace DynApproxIdx.Main.NativeGoodCombinedTextImage
open NativeGoodTextImage NativeGoodGlobalDictionaryImage NativeGoodPairedImage
open NativeNumericFormation (Pass)

/-- The persistent good-mode image keeps the raw fallback and parse hierarchy together with
the separate global name dictionary. -/
def Image (w sc M X E N C D H U σ B : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (es : List Op) (ts : List ℕ)
    (coins : ℕ) (m : ℕ → BitVec w) : Prop :=
  NativeGoodTextImage.Image w sc M X E N C D H U ops arenas es ts coins m ∧
  ∃ top, NativeGoodGlobalDictionaryImage.Holds σ B top (state m)

/-- The combined persistent image is stable under the memory frame used by the fixed-scale
invariant. -/
def StableSpec : Prop :=
  ∀ (w sc M X E N C D H U σ B : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) (es : List Op) (ts : List ℕ)
    (coins : ℕ) (a b : ℕ → BitVec w),
    Image w sc M X E N C D H U σ B ops arenas es ts coins a →
    (∀ j, 128 ≤ j → j ≠ FixedScaleController.header + 2 → b j = a j) →
    Image w sc M X E N C D H U σ B ops arenas es ts coins b

/-- Initialization gives both the empty-text parse image and the empty global dictionary image. -/
def InitSpec : Prop :=
  ∀ (w sc M X E N C b power k scale R B jobs σ : ℕ)
    (ops : ℕ → FragmentPass) (z : DynBrooks.Config w),
    FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale]))
      (FixedScaleController.observe z) →
    (∀ i, (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale])).mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ FixedScaleController.arenaSize b power scale →
    66 * FixedScaleController.arenaSize b power scale + 32 ≤ jobs →
    jobs + FixedScaleController.arenaSize b power scale + 1 < R →
    FixedScaleController.levels b scale + 1 < R →
    FixedScaleController.firstSource b scale ≤ FixedScaleController.arenaSize b power scale →
    160 ≤ FixedScaleController.firstSource b scale →
    (71 + FixedScaleController.levels b scale) * FixedScaleController.arenaSize b power scale < R →
    z.coinPos = 0 → R = RangeTree.RAM.cap σ →
    Image w sc M X E N C FixedScaleController.directory (FixedScaleController.levels b scale)
      (FixedScaleController.arenaSize b power scale) σ (FixedScaleController.arenaSize b power scale)
      ops (NativeParseLevelsInit.arenas R B jobs (FixedScaleController.arenaSize b power scale)
        (FixedScaleController.levels b scale)) [] [] 0 z.mem

end DynApproxIdx.Main.NativeGoodCombinedTextImage


