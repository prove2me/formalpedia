-- Prove2me | Definitions.hex_d2.hex_e3.Def_DynApproxIdx_Main_NativeParseLevelsSoundInit
-- name    : DynApproxIdx_Main_NativeParseLevelsSoundInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:50:30.116642+00:00
-- url     : https://prove2.me/theorems/d2e30800-e456-5d17-b999-e39dd20989d3
-- title:
--   Initialization of the sound parse-image invariant
-- statement:
--   After the fixed-scale initialization on zero memory, the persistent parse image for the standard run and half arenas holds, and each level's empty ordered-name tree is sound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeParseLevelsSoundInit
open FixedScaleController DirectoryParseRepair NativeNumericFormation
open DynBrooks
open RangeTree.RAM
open NativeParseLevelsInit NativeParseLevelsSoundAdvance NativeParseLevelsSound

/-- Initialization establishes the persistent parse image and the soundness invariant together. -/
def Spec : Prop :=
  ∀ (b power k s : ℕ) (before after : NatState) (R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ),
    let U := arenaSize b power s
    let H := levels b s
    Initialized b power k s before after → (∀ i, before.mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66*U+32 ≤ jobs → jobs+U+1 < R → H+1 < R →
    firstSource b s ≤ U → (71+H)*U < R →
    ImageWithSound ops (arenas R B jobs U H) directory H (firstSource b s) U (rows U)
      (fun _ => none) (fun _ => ∅) decs names after
end DynApproxIdx.Main.NativeParseLevelsSoundInit


